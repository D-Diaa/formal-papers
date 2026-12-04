module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.CStarAlgebra.State.Space
public import TauCeti.NoncommutativeGeometry.SmoothTorus.Topology

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import TauCeti.Analysis.Normed.Lp.DiscreteConvolution

/-!
# Left Regular (GNS) Representation, $C^*$-Completion, and Tracial Vacuum State on $A_\theta$

This module constructs the left regular (GNS) `⋆`-representation $\lambda_\theta$ of the smooth
noncommutative two-torus $\mathcal{A}_\theta$ (`TauCeti.SmoothNoncommutativeTorus θ`) on
$\ell^2(\mathbb{Z} \times \mathbb{Z}, \mathbb{C})$, its induced $C^*$-norm
$\|a\|_{C^*,\theta} = \|\lambda_\theta(a)\|$, the operator-norm $C^*$-completion
$A_\theta \subseteq \mathcal{B}(\ell^2(\mathbb{Z}^2, \mathbb{C}))$, the dense injective
`⋆`-embedding $\mathcal{A}_\theta \hookrightarrow A_\theta$, and the tracial vacuum state
$\tilde{\tau}_\theta \in \mathcal{S}(A_\theta)$.

## Main declarations

* `TauCeti.SmoothNoncommutativeTorus.leftRegularRep`,
  `TauCeti.SmoothNoncommutativeTorus.cstarNorm`: left regular `⋆`-representation $\lambda_\theta$
  and induced $C^*$-norm $\|a\|_{C^*,\theta} = \|\lambda_\theta(a)\|$.
* `TauCeti.SmoothNoncommutativeTorus.cstarSubalgebra`,
  `TauCeti.SmoothNoncommutativeTorus.toCStarSubalgebra`,
  `TauCeti.SmoothNoncommutativeTorus.vacuumState`: $C^*$-completion $A_\theta$, dense injective
  `⋆`-embedding $\mathcal{A}_\theta \hookrightarrow A_\theta$, and tracial vacuum state
  $\tilde{\tau}_\theta \in \mathcal{S}(A_\theta)$.
-/

public section
noncomputable section

open Complex Filter Metric Set Topology WeakDual
open scoped ComplexConjugate DiscreteConvolution ENNReal InnerProductSpace NNReal lp

namespace TauCeti.SmoothNoncommutativeTorus

/-! ### 1. Left Regular (GNS) Representation and $C^*$-Norm -/

section LeftRegularRep
variable {θ : ℝ}

/-- Absolute summability of the twisted left-convolution series defining `leftRegularRep`. -/
theorem summable_norm_leftRegularRep_term (a : SmoothNoncommutativeTorus θ) (ξ : ℓ^2(ℤ × ℤ, ℂ))
    (x : ℤ × ℤ) : Summable fun y ↦ ‖a.coeff y * ξ (x - y) * (twist θ y (x - y) : ℂ)‖ := by
  refine (a.isRapidDecay_coeff.summable_norm.mul_right ‖ξ‖).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun y ↦ ?_
  rw [norm_mul, Circle.norm_coe, mul_one, norm_mul]
  exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm (by norm_num) ξ (x - y)) (norm_nonneg _)

/-- Summability of the twisted left-convolution series defining `leftRegularRep`. -/
theorem summable_leftRegularRep_term (a : SmoothNoncommutativeTorus θ) (ξ : ℓ^2(ℤ × ℤ, ℂ))
    (x : ℤ × ℤ) : Summable fun y ↦ a.coeff y * ξ (x - y) * (twist θ y (x - y) : ℂ) :=
  (summable_norm_leftRegularRep_term a ξ x).of_norm

private theorem sum_norm_leftRegularRep_term_sq_le (a : SmoothNoncommutativeTorus θ)
    (ξ : ℓ^2(ℤ × ℤ, ℂ)) (s : Finset (ℤ × ℤ)) :
    ∑ x ∈ s, ‖∑' y, a.coeff y * ξ (x - y) * (twist θ y (x - y) : ℂ)‖ ^ (2 : ℝ) ≤
      ((∑' y, ‖a.coeff y‖) * ‖ξ‖) ^ (2 : ℝ) := by
  let f : ℤ × ℤ → ℝ≥0∞ := fun y ↦ ‖a.coeff y‖ₑ; let g : ℤ × ℤ → ℝ≥0∞ := fun z ↦ ‖ξ z‖ₑ
  have hf : (∑' y, f y) = ENNReal.ofReal (∑' y, ‖a.coeff y‖) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) a.isRapidDecay_coeff.summable_norm]
    exact tsum_congr fun _ ↦ (ofReal_norm _).symm
  have hg : (∑' z, g z ^ 2) = ENNReal.ofReal (‖ξ‖ ^ (2 : ℝ)) := by
    have hlp := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) ξ
    simp only [ENNReal.toReal_ofNat] at hlp
    rw [hlp, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
      (by simpa using (lp.memℓp ξ).summable (by norm_num))]
    exact tsum_congr fun _ ↦ by rw [Real.rpow_two, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hpt (x : ℤ × ℤ) :
      ENNReal.ofReal (‖∑' y, a.coeff y * ξ (x - y) * (twist θ y (x - y) : ℂ)‖ ^ (2 : ℝ)) ≤
        (f ⋆ᵣ₊ g) x ^ 2 := by
    rw [Real.rpow_two, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    refine pow_le_pow_left' (eNorm_tsum_le_tsum_eNorm.trans ?_) 2
    rw [DiscreteConvolution.addRingConvolution_eq_tsum_neg_add]
    exact le_of_eq (tsum_congr fun y ↦ by
      rw [eNorm_mul, eNorm_mul, show ‖(twist θ y (x - y) : ℂ)‖ₑ = 1 by
        rw [← ofReal_norm, Circle.norm_coe, ENNReal.ofReal_one], mul_one, sub_eq_neg_add])
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
  refine (Finset.sum_le_sum fun x _ ↦ hpt x).trans ((sum_le_tsum s).trans
    ((DiscreteConvolution.tsum_addRingConvolution_sq_le' f g).trans_eq ?_))
  rw [hf, hg, Real.rpow_two, Real.rpow_two, mul_pow,
    ← ENNReal.ofReal_pow (tsum_nonneg fun _ ↦ norm_nonneg _),
    ← ENNReal.ofReal_mul (by positivity)]

/-- Square-summability of the twisted left-convolution series for `leftRegularRep`. -/
theorem memℓp_leftRegularRep_term (a : SmoothNoncommutativeTorus θ) (ξ : ℓ^2(ℤ × ℤ, ℂ)) :
    Memℓp (fun x ↦ ∑' y, a.coeff y * ξ (x - y) * (twist θ y (x - y) : ℂ)) 2 :=
  memℓp_gen <| summable_of_sum_le (fun _ ↦ by positivity)
    (by simpa using sum_norm_leftRegularRep_term_sq_le a ξ)

private def leftRegularCLM (θ : ℝ) (a : SmoothNoncommutativeTorus θ) :
    ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ) :=
  LinearMap.mkContinuous
    { toFun ξ := ⟨fun x ↦ ∑' y, a.coeff y * ξ (x - y) * (twist θ y (x - y) : ℂ),
        memℓp_leftRegularRep_term a ξ⟩
      map_add' ξ η := by
        ext x; simp only [lp.coeFn_add, Pi.add_apply, mul_add, add_mul]
        exact (summable_leftRegularRep_term a ξ x).tsum_add (summable_leftRegularRep_term a η x)
      map_smul' c ξ := by
        ext x; simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          ← tsum_mul_left]; exact tsum_congr fun _ ↦ by ring }
    (∑' y, ‖a.coeff y‖) fun ξ ↦ lp.norm_le_of_forall_sum_le (p := 2) (by norm_num)
      (mul_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _) (norm_nonneg ξ)) fun s ↦ by
        simpa using sum_norm_leftRegularRep_term_sq_le a ξ s

private theorem leftRegularCLM_apply_single (a : SmoothNoncommutativeTorus θ) (z : ℤ × ℤ)
    (d : ℂ) (x : ℤ × ℤ) :
    leftRegularCLM θ a (lp.single 2 z d) x = a.coeff (x - z) * d * (twist θ (x - z) z : ℂ) := by
  change (∑' y, a.coeff y * (lp.single 2 z d : ℓ^2(ℤ × ℤ, ℂ)) (x - y) * _) = _
  rw [tsum_eq_single (x - z) fun y hy ↦ by
    have hne : x - y ≠ z := fun h ↦ hy (by rw [← h, sub_sub_cancel]); simp [lp.single_apply, hne]]
  simp [sub_sub_cancel]

private theorem clm_ext_single {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [T2Space E]
    {S T : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] E}
    (h : ∀ (z : ℤ × ℤ) (d : ℂ), S (lp.single 2 z d) = T (lp.single 2 z d)) : S = T := by
  ext ξ; exact (S.hasSum (lp.hasSum_single (by norm_num) ξ)).unique
    (by simpa only [h] using T.hasSum (lp.hasSum_single (by norm_num) ξ))

private theorem leftRegularCLM_mul (a b : SmoothNoncommutativeTorus θ) :
    leftRegularCLM θ (a * b) = leftRegularCLM θ a * leftRegularCLM θ b := by
  refine clm_ext_single fun z d ↦ ?_; ext x
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, leftRegularCLM_apply_single,
    coeff_mul, ← tsum_mul_right, ← tsum_mul_right]
  refine (tsum_congr fun y ↦ ?_).symm
  rw [leftRegularCLM_apply_single, show x - z - y = x - y - z by abel]
  have htw := congrArg ((↑) : Circle → ℂ) (twist_mul_twist_add (θ := θ) y (x - y - z) z)
  simp only [Circle.coe_mul, sub_add_cancel, show y + (x - y - z) = x - z by abel] at htw
  linear_combination (a.coeff y * b.coeff (x - y - z) * d) * htw.symm

private theorem leftRegularCLM_star (a : SmoothNoncommutativeTorus θ) :
    leftRegularCLM θ (star a) = star (leftRegularCLM θ a) := by
  rw [ContinuousLinearMap.star_eq_adjoint]; refine clm_ext_single fun z d ↦ ?_; ext x
  have hadj : ((leftRegularCLM θ a).adjoint (lp.single 2 z d)) x =
      conj (a.coeff (z - x) * (twist θ (z - x) x : ℂ)) * d := by
    have h1 : ((leftRegularCLM θ a).adjoint (lp.single 2 z d)) x =
        ⟪lp.single 2 x (1 : ℂ), (leftRegularCLM θ a).adjoint (lp.single 2 z d)⟫_ℂ := by
      rw [lp.inner_single_left]; simp
    rw [h1, ContinuousLinearMap.adjoint_inner_right, lp.inner_single_right,
      leftRegularCLM_apply_single]; simp [RCLike.inner_apply, mul_comm]
  rw [hadj, leftRegularCLM_apply_single, coeff_star, show -(x - z) = z - x from neg_sub x z,
    map_mul]
  have htw : (twist θ (x - z) (x - z) : ℂ) * (twist θ (x - z) z : ℂ) =
      conj (twist θ (z - x) x : ℂ) := by
    rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, twist_apply, twist_apply, twist_apply,
      ← AddChar.map_add_eq_mul, ← AddChar.map_neg_eq_inv]
    congr 2; push_cast [Prod.fst_sub, Prod.snd_sub]; ring
  linear_combination (conj (a.coeff (z - x)) * d) * htw

variable (θ) in
/-- The **left regular (GNS) representation** $\lambda_\theta$ of `SmoothNoncommutativeTorus θ` on
`ℓ^2(ℤ × ℤ, ℂ)` by twisted left convolution:
$(\lambda_\theta(a)\xi)_x = \sum_y a_y \xi_{x - y} e^{2\pi i \theta y_2 (x_1 - y_1)}$. -/
def leftRegularRep : SmoothNoncommutativeTorus θ →⋆ₐ[ℂ] ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ) where
  toFun := leftRegularCLM θ
  map_one' := by
    ext ξ x; change (∑' y, (1 : SmoothNoncommutativeTorus θ).coeff y * ξ (x - y) * _) = ξ x
    rw [tsum_eq_single 0 fun y hy ↦ by simp [hy]]; simp
  map_mul' := leftRegularCLM_mul
  map_zero' := by ext ξ x; change (∑' _ : ℤ × ℤ, (0 : ℂ) * _ * _) = 0; simp
  map_add' a b := by
    ext ξ x; change (∑' y, (a.coeff y + b.coeff y) * ξ (x - y) * _) = _ + _; simp only [add_mul]
    exact (summable_leftRegularRep_term a ξ x).tsum_add (summable_leftRegularRep_term b ξ x)
  commutes' r := by
    ext ξ x
    change (∑' y, (algebraMap ℂ (SmoothNoncommutativeTorus θ) r).coeff y * ξ (x - y) * _) = r * ξ x
    rw [algebraMap_eq_single, tsum_eq_single 0 fun y hy ↦ by simp [hy]]; simp
  map_star' := leftRegularCLM_star

/-- Pointwise series definition of `leftRegularRep`. -/
@[simp, grind =] theorem leftRegularRep_apply_coe (a : SmoothNoncommutativeTorus θ)
    (ξ : ℓ^2(ℤ × ℤ, ℂ)) (x : ℤ × ℤ) :
    leftRegularRep θ a ξ x = ∑' y, a.coeff y * ξ (x - y) * (twist θ y (x - y) : ℂ) := by rfl

/-- **Twisted $\ell^1 * \ell^2 \to \ell^2$ Young inequality** for `leftRegularRep`. -/
theorem norm_leftRegularRep_apply_le (a : SmoothNoncommutativeTorus θ) (ξ : ℓ^2(ℤ × ℤ, ℂ)) :
    ‖leftRegularRep θ a ξ‖ ≤ (∑' y, ‖a.coeff y‖) * ‖ξ‖ :=
  lp.norm_le_of_forall_sum_le (p := 2) (by norm_num)
    (mul_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _) (norm_nonneg ξ)) fun s ↦ by
      simpa using sum_norm_leftRegularRep_term_sq_le a ξ s

/-- Operator-norm $\ell^1$ bound `‖leftRegularRep θ a‖ ≤ ∑' y, ‖a.coeff y‖`. -/
theorem norm_leftRegularRep_le (a : SmoothNoncommutativeTorus θ) :
    ‖leftRegularRep θ a‖ ≤ ∑' y, ‖a.coeff y‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (tsum_nonneg fun _ ↦ norm_nonneg _)
    (norm_leftRegularRep_apply_le a)

/-- Action of `leftRegularRep θ a` on a coordinate vector `lp.single 2 z d`. -/
theorem leftRegularRep_apply_single (a : SmoothNoncommutativeTorus θ) (z : ℤ × ℤ) (d : ℂ)
    (x : ℤ × ℤ) :
    leftRegularRep θ a (lp.single 2 z d) x = a.coeff (x - z) * d * (twist θ (x - z) z : ℂ) :=
  leftRegularCLM_apply_single a z d x

/-- Evaluating `leftRegularRep θ a` on `lp.single 2 0 1` recovers the coefficients of `a`. -/
theorem leftRegularRep_apply_single_zero_one (a : SmoothNoncommutativeTorus θ) (x : ℤ × ℤ) :
    leftRegularRep θ a (lp.single 2 0 1) x = a.coeff x := by rw [leftRegularRep_apply_single]; simp

/-- Action of `leftRegularRep θ (single y c)` on a coordinate vector `lp.single 2 z d`. -/
@[simp, grind =] theorem leftRegularRep_single_apply_single (y z : ℤ × ℤ) (c d : ℂ) :
    leftRegularRep θ (single y c) (lp.single 2 z d) =
      lp.single 2 (y + z) (c * d * (twist θ y z : ℂ)) := by
  ext x; rw [leftRegularRep_apply_single, coeff_single]
  rcases eq_or_ne x (y + z) with rfl | hx
  · simp [add_sub_cancel_right]
  · have hne : x - z ≠ y := fun h ↦ hx (by rw [← h, sub_add_cancel])
    simp [lp.single_apply, hx, hne]

variable (θ) in
/-- The **$C^*$-norm** $\|a\|_{C^*,\theta} = \|\lambda_\theta(a)\|$ induced on
`SmoothNoncommutativeTorus θ` by the left regular representation. -/
def cstarNorm (a : SmoothNoncommutativeTorus θ) : ℝ := ‖leftRegularRep θ a‖

/-- Definitional formula for `cstarNorm`. -/
theorem cstarNorm_def (θ : ℝ) (a : SmoothNoncommutativeTorus θ) :
    cstarNorm θ a = ‖leftRegularRep θ a‖ := by rfl

private instance instNontrivialL2IntProd : Nontrivial ℓ^2(ℤ × ℤ, ℂ) :=
  (lp.isometry_single (E := fun _ : ℤ × ℤ ↦ ℂ) (p := 2) 0).injective.nontrivial

/-- The $C^*$-norm of `0` is `0`. -/
@[simp, grind =] theorem cstarNorm_zero : cstarNorm θ 0 = 0 := by simp [cstarNorm]

/-- The $C^*$-norm of the unit `1` is `1`. -/
@[simp, grind =] theorem cstarNorm_one : cstarNorm θ 1 = 1 := by simp [cstarNorm]

/-- `cstarNorm θ` is invariant under negation. -/
@[simp, grind =] theorem cstarNorm_neg (a : SmoothNoncommutativeTorus θ) :
    cstarNorm θ (-a) = cstarNorm θ a := by simp [cstarNorm]

/-- `cstarNorm θ` is invariant under the involution `star`. -/
@[simp, grind =] theorem cstarNorm_star (a : SmoothNoncommutativeTorus θ) :
    cstarNorm θ (star a) = cstarNorm θ a := by
  rw [cstarNorm_def, map_star, norm_star (leftRegularRep θ a), ← cstarNorm_def]

/-- `cstarNorm θ` is absolutely homogeneous with respect to complex scalar multiplication. -/
@[simp, grind =] theorem cstarNorm_smul (c : ℂ) (a : SmoothNoncommutativeTorus θ) :
    cstarNorm θ (c • a) = ‖c‖ * cstarNorm θ a := by simp [cstarNorm, norm_smul]

/-- The $C^*$-identity `cstarNorm θ (star a * a) = cstarNorm θ a ^ 2`. -/
@[simp, grind =] theorem cstarNorm_star_mul_self (a : SmoothNoncommutativeTorus θ) :
    cstarNorm θ (star a * a) = cstarNorm θ a ^ 2 := by
  rw [cstarNorm_def, map_mul, map_star, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.norm_adjoint_comp_self, ← sq, ← cstarNorm_def]

/-- Nonnegativity of `cstarNorm`. -/
theorem cstarNorm_nonneg (a : SmoothNoncommutativeTorus θ) : 0 ≤ cstarNorm θ a := norm_nonneg _

/-- Subadditivity of `cstarNorm`. -/
theorem cstarNorm_add_le (a b : SmoothNoncommutativeTorus θ) :
    cstarNorm θ (a + b) ≤ cstarNorm θ a + cstarNorm θ b := by
  simpa [cstarNorm] using norm_add_le (leftRegularRep θ a) (leftRegularRep θ b)

/-- Submultiplicativity of `cstarNorm`. -/
theorem cstarNorm_mul_le (a b : SmoothNoncommutativeTorus θ) :
    cstarNorm θ (a * b) ≤ cstarNorm θ a * cstarNorm θ b := by
  simpa [cstarNorm] using norm_mul_le (leftRegularRep θ a) (leftRegularRep θ b)

/-- **Lower $\ell^2$ bound** $\bigl(\sum_x \|a_x\|^2\bigr)^{1/2} \le \|a\|_{C^*,\theta}$. -/
theorem sqrt_tsum_norm_coeff_sq_le_cstarNorm (a : SmoothNoncommutativeTorus θ) :
    Real.sqrt (∑' x, ‖a.coeff x‖ ^ 2) ≤ cstarNorm θ a := by
  let e₀ : ℓ^2(ℤ × ℤ, ℂ) := lp.single 2 (0 : ℤ × ℤ) (1 : ℂ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, lp.norm_single]
  have hsq : ∑' x, ‖a.coeff x‖ ^ 2 = ‖leftRegularRep θ a e₀‖ ^ 2 := by
    have hlp := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (leftRegularRep θ a e₀)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, e₀] at hlp
    exact (tsum_congr fun x ↦ by rw [leftRegularRep_apply_single_zero_one]).trans hlp.symm
  rw [hsq, Real.sqrt_sq (norm_nonneg _), cstarNorm_def]
  simpa [he₀] using (leftRegularRep θ a).le_opNorm e₀

/-- **Upper $\ell^1$ bound** $\|a\|_{C^*,\theta} \le \sum_x \|a_x\|$. -/
theorem cstarNorm_le_tsum_norm_coeff (a : SmoothNoncommutativeTorus θ) :
    cstarNorm θ a ≤ ∑' x, ‖a.coeff x‖ := norm_leftRegularRep_le a

/-- The $\ell^1$ sum of the coefficient norms coincides with the $0$-th Fréchet seminorm. -/
theorem tsum_norm_coeff_eq_seminorm_zero (a : SmoothNoncommutativeTorus θ) :
    (∑' x, ‖a.coeff x‖) = seminorm θ 0 a := by simp [seminorm_apply]

/-- Bound on `cstarNorm` by the $0$-th Fréchet seminorm `seminorm θ 0`. -/
theorem cstarNorm_le_seminorm_zero (a : SmoothNoncommutativeTorus θ) :
    cstarNorm θ a ≤ seminorm θ 0 a :=
  (cstarNorm_le_tsum_norm_coeff a).trans_eq (tsum_norm_coeff_eq_seminorm_zero a)

/-- The $C^*$-norm of a single Fourier mode `single x c` equals `‖c‖`. -/
@[simp, grind =] theorem cstarNorm_single (x : ℤ × ℤ) (c : ℂ) : cstarNorm θ (single x c) = ‖c‖ := by
  refine le_antisymm (by simpa using cstarNorm_le_seminorm_zero (θ := θ) (single x c)) ?_
  have hlow := sqrt_tsum_norm_coeff_sq_le_cstarNorm (θ := θ) (single x c)
  rw [tsum_eq_single x fun y hy ↦ by simp [hy]] at hlow; simpa [Real.sqrt_sq] using hlow

/-- **Faithfulness of the left regular representation**: `leftRegularRep θ` is injective. -/
theorem leftRegularRep_injective : Function.Injective (leftRegularRep θ) := fun a b hab ↦ by
  ext x; simpa only [leftRegularRep_apply_single_zero_one] using
    congrArg (fun T : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ) ↦ T (lp.single 2 0 1) x) hab

/-- Definiteness of `cstarNorm θ`: `cstarNorm θ a = 0` if and only if `a = 0`. -/
@[simp, grind =] theorem cstarNorm_eq_zero_iff (a : SmoothNoncommutativeTorus θ) :
    cstarNorm θ a = 0 ↔ a = 0 := by
  rw [cstarNorm_def, norm_eq_zero, map_eq_zero_iff (leftRegularRep θ) leftRegularRep_injective]

/-- Continuity of `leftRegularRep θ` from the Fréchet topology to the operator-norm topology. -/
@[fun_prop] theorem continuous_leftRegularRep : Continuous (leftRegularRep θ) :=
  continuous_iff_continuousAt.2 fun a ↦ Metric.tendsto_nhds.2 fun ε hε ↦ by
    filter_upwards [((withSeminorms θ).tendsto_nhds id a).1 tendsto_id 0 ε hε] with b hb
    rw [dist_eq_norm, ← map_sub, ← cstarNorm_def]
    exact (cstarNorm_le_seminorm_zero (b - a)).trans_lt (by simpa using hb)

end LeftRegularRep

/-! ### 2. $C^*$-Completion $A_\theta$ and Tracial Vacuum State $\tilde{\tau}_\theta$ -/

section CStarCompletion
variable {θ : ℝ}

variable (θ) in
/-- The **noncommutative two-torus $C^*$-algebra** $A_\theta$, realized as the operator-norm
closure of the range of `leftRegularRep θ` inside `ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ)`. -/
def cstarSubalgebra : StarSubalgebra ℂ (ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ)) :=
  (leftRegularRep θ).range.topologicalClosure

/-- Definitional formula for `cstarSubalgebra`. -/
theorem cstarSubalgebra_def (θ : ℝ) :
    cstarSubalgebra θ = (leftRegularRep θ).range.topologicalClosure := by rfl

/-- Direct `NormedSpace ℂ` instance on `cstarSubalgebra θ`. -/
instance instNormedSpaceCStarSubalgebra (θ : ℝ) : NormedSpace ℂ (cstarSubalgebra θ) where
  norm_smul_le c x := norm_smul_le c (x : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ))

/-- `cstarSubalgebra θ` is norm-closed in `ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ)`. -/
instance instIsClosedCStarSubalgebra (θ : ℝ) :
    IsClosed (cstarSubalgebra θ : Set (ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ))) :=
  StarSubalgebra.isClosed_topologicalClosure _

/-- `↥(cstarSubalgebra θ)` is a `StarOrderedRing` under the induced operator order. -/
instance instStarOrderedRingCStarSubalgebra (θ : ℝ) : StarOrderedRing (cstarSubalgebra θ) :=
  (fun {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : StarSubalgebra ℂ (H →L[ℂ] H)) [IsClosed (S : Set (H →L[ℂ] H))] ↦
    (inferInstance : StarOrderedRing S)) (cstarSubalgebra θ)

/-- `cstarSubalgebra θ` is nontrivial for every `θ : ℝ`. -/
instance instNontrivialCStarSubalgebra (θ : ℝ) : Nontrivial (cstarSubalgebra θ) :=
  ⟨⟨0, 1, fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩⟩

/-- Every operator in the image of `leftRegularRep θ` belongs to `cstarSubalgebra θ`. -/
theorem leftRegularRep_mem_cstarSubalgebra (a : SmoothNoncommutativeTorus θ) :
    leftRegularRep θ a ∈ cstarSubalgebra θ := StarSubalgebra.le_topologicalClosure _ ⟨a, rfl⟩

variable (θ) in
/-- The canonical `⋆`-algebra embedding $\mathcal{A}_\theta \hookrightarrow A_\theta$ into
`cstarSubalgebra θ`. -/
def toCStarSubalgebra : SmoothNoncommutativeTorus θ →⋆ₐ[ℂ] cstarSubalgebra θ where
  toFun a := ⟨leftRegularRep θ a, leftRegularRep_mem_cstarSubalgebra a⟩
  map_one' := Subtype.ext (map_one (leftRegularRep θ))
  map_mul' a b := Subtype.ext (map_mul (leftRegularRep θ) a b)
  map_zero' := Subtype.ext (map_zero (leftRegularRep θ))
  map_add' a b := Subtype.ext (map_add (leftRegularRep θ) a b)
  commutes' r := Subtype.ext ((leftRegularRep θ).commutes r)
  map_star' a := Subtype.ext (map_star (leftRegularRep θ) a)

/-- Definitional characterization of `toCStarSubalgebra` via `leftRegularRep`. -/
@[simp, grind =] theorem coe_toCStarSubalgebra (a : SmoothNoncommutativeTorus θ) :
    (toCStarSubalgebra θ a : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ)) = leftRegularRep θ a := by rfl

/-- `toCStarSubalgebra θ (single x c)` scales linearly in the scalar coefficient `c`. -/
theorem toCStarSubalgebra_single_eq_smul (x : ℤ × ℤ) (c : ℂ) :
    toCStarSubalgebra θ (single x c) = c • toCStarSubalgebra θ (single x 1) := by
  rw [← map_smul, smul_single, mul_one]

/-- `toCStarSubalgebra θ` is injective. -/
theorem toCStarSubalgebra_injective : Function.Injective (toCStarSubalgebra θ) :=
  fun _ _ h ↦ leftRegularRep_injective (congrArg Subtype.val h)

/-- `toCStarSubalgebra θ` has operator-norm dense range in `cstarSubalgebra θ`. -/
theorem denseRange_toCStarSubalgebra : DenseRange (toCStarSubalgebra θ) := by
  rw [Metric.denseRange_iff]; intro T ε hε
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := Metric.mem_closure_iff.1 T.2 ε hε; exact ⟨a, ha⟩

/-- Operator norm of `leftRegularRep θ a` expressed via `cstarNorm θ a`. -/
@[simp, grind =] theorem norm_leftRegularRep (a : SmoothNoncommutativeTorus θ) :
    ‖leftRegularRep θ a‖ = cstarNorm θ a := by rfl

/-- `toCStarSubalgebra θ` preserves the $C^*$-norm `cstarNorm θ`. -/
@[grind =] theorem norm_toCStarSubalgebra (a : SmoothNoncommutativeTorus θ) :
    ‖toCStarSubalgebra θ a‖ = cstarNorm θ a := by rfl

/-- Continuity of `toCStarSubalgebra θ` from the Fréchet topology to `cstarSubalgebra θ`. -/
@[fun_prop] theorem continuous_toCStarSubalgebra : Continuous (toCStarSubalgebra θ) :=
  continuous_leftRegularRep.subtype_mk _

private def vacuumCLM (θ : ℝ) : cstarSubalgebra θ →L[ℂ] ℂ := LinearMap.mkContinuous
    { toFun T := ⟪lp.single 2 (0 : ℤ × ℤ) (1 : ℂ),
        (T : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ)) (lp.single 2 0 1)⟫_ℂ
      map_add' S T := by simp [inner_add_right]
      map_smul' c T := by simp [inner_smul_right] }
    1 fun T ↦ by
      let e₀ : ℓ^2(ℤ × ℤ, ℂ) := lp.single 2 (0 : ℤ × ℤ) (1 : ℂ)
      have he₀ : ‖e₀‖ = 1 := by simp [e₀, lp.norm_single]
      refine (norm_inner_le_norm (𝕜 := ℂ) e₀
        ((T : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ)) e₀)).trans ?_
      rw [he₀, one_mul]; simpa [he₀] using (T : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ)).le_opNorm e₀

variable (θ) in
/-- The **vacuum tracial state** $\tilde{\tau}_\theta \in \mathrm{WeakDual}\,\mathbb{C}\,A_\theta$
defined by the vector state $\tilde{\tau}_\theta(T) = \langle e_{(0,0)}, T e_{(0,0)} \rangle$. -/
def vacuumState : WeakDual ℂ (cstarSubalgebra θ) := StrongDual.toWeakDual (vacuumCLM θ)

/-- Evaluation of `vacuumState θ T` as the inner product with `lp.single 2 0 1`. -/
@[grind =] theorem vacuumState_apply (T : cstarSubalgebra θ) :
    vacuumState θ T = ⟪lp.single 2 (0 : ℤ × ℤ) (1 : ℂ),
      (T : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ)) (lp.single 2 0 1)⟫_ℂ := by rfl

/-- Evaluation of `vacuumState θ T` as the `(0, 0)`-coordinate of `T (lp.single 2 0 1)`. -/
theorem vacuumState_eq_apply_single_zero (T : cstarSubalgebra θ) :
    vacuumState θ T = (T : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ)) (lp.single 2 0 1) 0 := by
  rw [vacuumState_apply, lp.inner_single_left]; simp

/-- The vacuum state `vacuumState θ` maps the unit `1` to `1`. -/
@[simp, grind =] theorem vacuumState_one : vacuumState θ 1 = 1 := by
  rw [vacuumState_eq_apply_single_zero]; simp

/-- The vacuum functional `vacuumState θ` belongs to `TauCeti.stateSpace (cstarSubalgebra θ)`. -/
theorem vacuumState_mem_stateSpace : vacuumState θ ∈ TauCeti.stateSpace (cstarSubalgebra θ) := by
  rw [TauCeti.mem_stateSpace_iff_norm_eq_one_and_map_one]
  refine ⟨le_antisymm (show ‖vacuumCLM θ‖ ≤ 1 from LinearMap.mkContinuous_norm_le _ zero_le_one _)
    ?_, vacuumState_one⟩
  simpa [vacuumState_one] using (toStrongDual (vacuumState θ)).le_opNorm (1 : cstarSubalgebra θ)

/-- On the dense smooth subalgebra, `vacuumState θ` agrees with the canonical trace `trace θ`. -/
@[simp, grind =] theorem vacuumState_toCStarSubalgebra (a : SmoothNoncommutativeTorus θ) :
    vacuumState θ (toCStarSubalgebra θ a) = trace θ a := by
  rw [vacuumState_eq_apply_single_zero, coe_toCStarSubalgebra,
    leftRegularRep_apply_single_zero_one, trace_apply]

/-- **Traciality of `vacuumState θ`** on `cstarSubalgebra θ`. -/
theorem vacuumState_mul_comm (S T : cstarSubalgebra θ) :
    vacuumState θ (S * T) = vacuumState θ (T * S) := by
  have hcont : Continuous (fun X : cstarSubalgebra θ ↦ vacuumState θ X) :=
    (toStrongDual (vacuumState θ)).continuous
  exact congrFun ((denseRange_toCStarSubalgebra.prodMap denseRange_toCStarSubalgebra).equalizer
    (hcont.comp (continuous_fst.mul continuous_snd))
    (hcont.comp (continuous_snd.mul continuous_fst))
    (funext fun p ↦ by
      dsimp [Prod.map]
      rw [← map_mul, ← map_mul, vacuumState_toCStarSubalgebra, vacuumState_toCStarSubalgebra,
        trace_mul_comm])) (S, T)

end CStarCompletion

end TauCeti.SmoothNoncommutativeTorus
