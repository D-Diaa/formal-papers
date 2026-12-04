module

public import PaperLib.Analysis.PDE.MongeAmpere.BoundaryRegularity
public import Mathlib.Analysis.Convex.Strong

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Calculus.Morse.Linearization
import TauCeti.Analysis.Convex.Strong
import TauCeti.Analysis.Matrix.MinkowskiDeterminant
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Abreu-Generator Concavity, Determinant–Trace Inequalities, and Semiconvex Taylor Bounds

standard Lean axioms Layer-3 analytical foundation for power-determinant Abreu functionals,
fourth-order
cofactor-operator chain-rule estimates, and general strong-convexity / semiconvexity Taylor and
midpoint inequalities:

1. **Power-determinant Abreu generator**:
   `abreuGenerator θ t = log t` for `θ = 0` and `(t ^ θ - 1) / θ` for `θ ≠ 0`, together with the
   scaled composition `abreuGeneratorScaled n θ t = abreuGenerator θ (t ^ n)`, exact first and
   second derivatives on `(0, ∞)`, strict concavity on `(0, ∞)` for `n ≥ 1` and `θ < 1 / n`,
   tangent-line inequalities, and the uniform upper bound `abreuGenerator θ t ≤ n (t ^ (1/n) - 1)`.
2. **SPD matrix determinant–trace and Abreu concavity inequalities**:
   AM–GM bound `n * det(A) ^ (1/n) ≤ tr(A)`, trace upper bound `abreuGenerator θ (det A) ≤ tr(A)`,
   first-order concavity of `det ^ (1/n)` and `abreuGenerator θ ∘ det` against `tr(adj(A) (B - A))`,
   and the symmetric nonpositivity identity for pairs of positive-definite matrices.
3. **Fourth-order chain-rule bound**:
   uniform bounds depending only on dimension `n` and `C⁴` Hessian/derivative bound `M` for
   `|ℒ_{cof(D²u), 0, 0} ((det D²u) ^ (θ - 1))(x)| ≤ C * (det D²u(x)) ^ (θ - 3)` and
   `≤ C * d ^ (-3)` when `0 < d ≤ det D²u(x)`, `d ≤ 1`, and `0 ≤ θ ≤ 1`.
4. **Semiconvexity and strong convexity Taylor & midpoint inequalities**:
   second-order characterization of `StrongConvexOn` for arbitrary `c : ℝ` (covering both strong
   convexity `c > 0` and semiconvexity `c < 0`) in 1D and on any real inner product space `E`,
   yielding first-order Taylor lower bounds and midpoint inequalities.
5. **Concrete positive and sharpness witnesses**:
   explicit evaluations on `ℝ²` and `2 × 2` SPD matrices, failure of Abreu concavity for
   `θ = 1 > 1 / 2`, active fourth-order paraboloid witness, and strong-convexity / semiconvexity
   quadratic witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `TauCeti.PDE.abreuGenerator`, `TauCeti.PDE.abreuGenerator_def`,
  `TauCeti.PDE.abreuGenerator_apply`, `TauCeti.PDE.abreuGenerator_zero`,
  `TauCeti.PDE.abreuGenerator_of_ne_zero`, `TauCeti.PDE.abreuGenerator_one`.
* `TauCeti.PDE.abreuGeneratorScaled`, `TauCeti.PDE.abreuGeneratorScaled_def`,
  `TauCeti.PDE.abreuGeneratorScaled_apply`.
* `TauCeti.PDE.hasDerivAt_abreuGenerator`, `TauCeti.PDE.hasDerivAt_rpow_sub_one`,
  `TauCeti.PDE.hasDerivAt_deriv_rpow_sub_one`, `TauCeti.PDE.hasDerivAt_abreuGeneratorScaled`,
  `TauCeti.PDE.strictConcaveOn_abreuGeneratorScaled`,
  `TauCeti.PDE.concaveOn_abreuGeneratorScaled`, `TauCeti.PDE.abreuGeneratorScaled_sub_le`,
  `TauCeti.PDE.abreuGenerator_le_mul_rpow_sub_one`.
* `TauCeti.PDE.mul_det_rpow_le_trace`, `TauCeti.PDE.abreuGenerator_det_le_trace`,
  `TauCeti.PDE.det_rpow_sub_le_adjugate_trace`, `TauCeti.PDE.abreuGenerator_det_sub_le`,
  `TauCeti.PDE.abreu_symmetric_trace_nonpos`.
* `TauCeti.PDE.abs_nonDivergenceOp_cofactor_det_rpow_le`,
  `TauCeti.PDE.exists_abs_nonDivergenceOp_cofactor_det_rpow_le`,
  `TauCeti.PDE.exists_abs_nonDivergenceOp_cofactor_det_rpow_le_rpow_neg_three`.
* `TauCeti.PDE.strongConvexOn_of_deriv2_ge`, `TauCeti.PDE.sub_ge_deriv_mul_add_of_deriv2_ge`,
  `TauCeti.PDE.midpoint_le_of_strongConvexOn`, `TauCeti.PDE.midpoint_le_of_deriv2_ge`,
  `TauCeti.PDE.strongConvexOn_of_fderiv2_ge`,
  `TauCeti.PDE.strongConvexOn_of_inner_fderiv_gradient_ge`,
  `TauCeti.PDE.sub_ge_inner_gradient_add_of_fderiv2_ge`,
  `TauCeti.PDE.sub_ge_inner_gradient_add_of_inner_fderiv_gradient_ge`,
  `TauCeti.PDE.midpoint_le_of_fderiv2_ge`,
  `TauCeti.PDE.midpoint_le_of_inner_fderiv_gradient_ge`.
* `TauCeti.PDE.abreuGenerator_matrix_positive_witness`,
  `TauCeti.PDE.not_concaveOn_abreuGeneratorScaled_sharpness`,
  `TauCeti.PDE.abreuGenerator_det_sub_sharpness_witness`,
  `TauCeti.PDE.nonDivergenceOp_cofactor_det_rpow_bowl_witness`,
  `TauCeti.PDE.strongConvex_and_semiconvex_quadratic_witness`.
-/

public section

noncomputable section

open PaperLib.PDE (det_mongeAmpereHessian mongeAmpereCofactor mongeAmpereCofactor_apply
  mongeAmpereDet mongeAmpereDet_mongeAmpereBowl mongeAmpereHessian mongeAmpereHessian_apply
  mongeAmpereHessian_mongeAmpereBowl)
namespace TauCeti.PDE

open Filter InnerProductSpace Matrix Set Topology
open scoped ContDiff Gradient RealInnerProductSpace

/-! ### Section 1: Power-determinant Abreu generator -/

section AbreuGenerator

/-- Power-determinant Abreu generator `F_θ(t)`, equal to `log t` when `θ = 0` and `(t ^ θ - 1) / θ`
when `θ ≠ 0`. -/
def abreuGenerator (θ t : ℝ) : ℝ :=
  if θ = 0 then Real.log t else (t ^ θ - 1) / θ

/-- Function-level unfolding of `abreuGenerator`. -/
theorem abreuGenerator_def (θ : ℝ) :
    abreuGenerator θ = fun t ↦ if θ = 0 then Real.log t else (t ^ θ - 1) / θ := by
  funext t
  rw [abreuGenerator]

/-- Pointwise evaluation of `abreuGenerator`. -/
theorem abreuGenerator_apply (θ t : ℝ) :
    abreuGenerator θ t = if θ = 0 then Real.log t else (t ^ θ - 1) / θ := by
  rw [abreuGenerator]

/-- At `θ = 0`, the Abreu generator is `Real.log`. -/
@[simp, grind =]
theorem abreuGenerator_zero (t : ℝ) : abreuGenerator 0 t = Real.log t := by
  simp [abreuGenerator_apply]

/-- For `θ ≠ 0`, the Abreu generator is `(t ^ θ - 1) / θ`. -/
@[simp, grind =]
theorem abreuGenerator_of_ne_zero {θ : ℝ} (hθ : θ ≠ 0) (t : ℝ) :
    abreuGenerator θ t = (t ^ θ - 1) / θ := by
  simp [abreuGenerator_apply, hθ]

/-- At `t = 1`, the Abreu generator vanishes for every `θ : ℝ`. -/
@[simp]
theorem abreuGenerator_one (θ : ℝ) : abreuGenerator θ 1 = 0 := by
  by_cases hθ : θ = 0
  · subst hθ; simp
  · simp [hθ]

/-- Scaled Abreu generator `s ↦ abreuGenerator θ (s ^ n)` tailored to `n × n` determinants. -/
def abreuGeneratorScaled (n : ℕ) (θ t : ℝ) : ℝ :=
  abreuGenerator θ (t ^ n)

/-- Function-level unfolding of `abreuGeneratorScaled`. -/
theorem abreuGeneratorScaled_def (n : ℕ) (θ : ℝ) :
    abreuGeneratorScaled n θ = fun t ↦ abreuGenerator θ (t ^ n) := by
  funext t
  rw [abreuGeneratorScaled]

/-- Pointwise evaluation of `abreuGeneratorScaled`. -/
@[simp, grind =]
theorem abreuGeneratorScaled_apply (n : ℕ) (θ t : ℝ) :
    abreuGeneratorScaled n θ t = abreuGenerator θ (t ^ n) := by
  rw [abreuGeneratorScaled]

/-- Exact derivative of `abreuGenerator θ` at any `t > 0`:
`(abreuGenerator θ)'(t) = t ^ (θ - 1)`. -/
theorem hasDerivAt_abreuGenerator {θ t : ℝ} (ht : 0 < t) :
    HasDerivAt (abreuGenerator θ) (t ^ (θ - 1)) t := by
  by_cases hθ : θ = 0
  · subst hθ
    have hfun : abreuGenerator 0 = Real.log := funext abreuGenerator_zero
    rw [hfun, zero_sub, Real.rpow_neg_one]
    exact Real.hasDerivAt_log ht.ne'
  · have hfun : abreuGenerator θ = fun s ↦ (s ^ θ - 1) / θ :=
      funext (abreuGenerator_of_ne_zero hθ)
    rw [hfun]
    have hr : HasDerivAt (fun s : ℝ ↦ s ^ θ) (θ * t ^ (θ - 1)) t := by
      simpa [mul_comm] using Real.hasDerivAt_rpow_const (p := θ) (Or.inl ht.ne')
    have hsub : HasDerivAt (fun s : ℝ ↦ s ^ θ - 1) (θ * t ^ (θ - 1)) t := by
      simpa using hr.sub_const (1 : ℝ)
    have hdiv := hsub.div_const θ
    simpa [mul_div_cancel_left₀ _ hθ] using hdiv

/-- First derivative of `s ↦ s ^ (θ - 1)` at any `t > 0`. -/
theorem hasDerivAt_rpow_sub_one {θ t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ s ^ (θ - 1)) ((θ - 1) * t ^ (θ - 2)) t := by
  have h := Real.hasDerivAt_rpow_const (p := θ - 1) (Or.inl ht.ne')
  have hexp : θ - 1 - 1 = θ - 2 := by ring
  simpa [hexp, mul_comm] using h

/-- Second derivative of `s ↦ s ^ (θ - 1)` at any `t > 0`, expressed as the derivative of its
first derivative function. -/
theorem hasDerivAt_deriv_rpow_sub_one {θ t : ℝ} (ht : 0 < t) :
    HasDerivAt (deriv (fun s : ℝ ↦ s ^ (θ - 1))) ((θ - 1) * (θ - 2) * t ^ (θ - 3)) t := by
  have heq : deriv (fun s : ℝ ↦ s ^ (θ - 1)) =ᶠ[𝓝 t] fun s ↦ (θ - 1) * s ^ (θ - 2) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    exact (hasDerivAt_rpow_sub_one hs).deriv
  have h1 : HasDerivAt (fun s : ℝ ↦ s ^ (θ - 2)) ((θ - 2) * t ^ (θ - 3)) t := by
    have h := Real.hasDerivAt_rpow_const (p := θ - 2) (Or.inl ht.ne')
    have hexp : θ - 2 - 1 = θ - 3 := by ring
    simpa [hexp, mul_comm] using h
  have h2 := h1.const_mul (θ - 1)
  rw [← mul_assoc] at h2
  exact h2.congr_of_eventuallyEq heq

/-- Exact derivative of `abreuGeneratorScaled n θ` at any `t > 0`:
`(abreuGeneratorScaled n θ)'(t) = n * t ^ (n * θ - 1)`. -/
theorem hasDerivAt_abreuGeneratorScaled {n : ℕ} {θ t : ℝ} (ht : 0 < t) :
    HasDerivAt (abreuGeneratorScaled n θ) ((n : ℝ) * t ^ ((n : ℝ) * θ - 1)) t := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hfun : abreuGeneratorScaled 0 θ = fun _ ↦ (0 : ℝ) := by
      funext s; simp
    rw [hfun, Nat.cast_zero, zero_mul]
    exact hasDerivAt_const t (0 : ℝ)
  · have hcomp := (hasDerivAt_abreuGenerator (θ := θ) (pow_pos ht n)).comp t (hasDerivAt_pow n t)
    have hfun : abreuGeneratorScaled n θ = abreuGenerator θ ∘ (fun s : ℝ ↦ s ^ n) := rfl
    rw [hfun]
    have hval : (t ^ n) ^ (θ - 1) * ((n : ℝ) * t ^ (n - 1)) =
        (n : ℝ) * t ^ ((n : ℝ) * θ - 1) := by
      rw [← Real.rpow_natCast t n, ← Real.rpow_mul ht.le, ← Real.rpow_natCast t (n - 1)]
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.succ_le_of_lt hn), Nat.cast_one]
      rw [hcast, mul_left_comm, ← Real.rpow_add ht]
      congr 2
      ring
    rwa [hval] at hcomp

/-- Second derivative of `abreuGeneratorScaled n θ` at any `t > 0`. -/
private lemma hasDerivAt_deriv_abreuGeneratorScaled {n : ℕ} {θ t : ℝ} (ht : 0 < t) :
    HasDerivAt (deriv (abreuGeneratorScaled n θ))
      ((n : ℝ) * ((n : ℝ) * θ - 1) * t ^ ((n : ℝ) * θ - 2)) t := by
  have heq : deriv (abreuGeneratorScaled n θ) =ᶠ[𝓝 t]
      fun s ↦ (n : ℝ) * s ^ ((n : ℝ) * θ - 1) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    exact (hasDerivAt_abreuGeneratorScaled hs).deriv
  have h1 : HasDerivAt (fun s : ℝ ↦ s ^ ((n : ℝ) * θ - 1))
      (((n : ℝ) * θ - 1) * t ^ ((n : ℝ) * θ - 2)) t := by
    have h := Real.hasDerivAt_rpow_const (p := (n : ℝ) * θ - 1) (Or.inl ht.ne')
    have hexp : (n : ℝ) * θ - 1 - 1 = (n : ℝ) * θ - 2 := by ring
    rwa [hexp] at h
  have h2 := h1.const_mul (n : ℝ)
  rw [← mul_assoc] at h2
  exact h2.congr_of_eventuallyEq heq

/-- For `n ≥ 1` and `θ < 1 / n`, `abreuGeneratorScaled n θ` is strictly concave on `(0, ∞)`. -/
theorem strictConcaveOn_abreuGeneratorScaled {n : ℕ} {θ : ℝ} (hn : 1 ≤ n)
    (hθ : θ < 1 / (n : ℝ)) :
    StrictConcaveOn ℝ (Ioi (0 : ℝ)) (abreuGeneratorScaled n θ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hn)
  have hnt : (n : ℝ) * θ - 1 < 0 := by
    have : (n : ℝ) * θ < 1 := by
      rwa [lt_div_iff₀' hn_pos] at hθ
    linarith
  refine strictConcaveOn_of_deriv2_neg (convex_Ioi (0 : ℝ))
    (fun t ht ↦ (hasDerivAt_abreuGeneratorScaled ht).continuousAt.continuousWithinAt) ?_
  intro t ht
  rw [interior_Ioi] at ht
  simp only [Function.iterate_succ, Function.iterate_zero, id_eq, Function.comp_apply]
  rw [(hasDerivAt_deriv_abreuGeneratorScaled ht).deriv]
  have hpow : 0 < t ^ ((n : ℝ) * θ - 2) := Real.rpow_pos_of_pos ht _
  have hneg : (n : ℝ) * ((n : ℝ) * θ - 1) < 0 := mul_neg_of_pos_of_neg hn_pos hnt
  exact mul_neg_of_neg_of_pos hneg hpow

/-- For `n ≥ 1` and `θ ≤ 1 / n`, `abreuGeneratorScaled n θ` is concave on `(0, ∞)`. -/
theorem concaveOn_abreuGeneratorScaled {n : ℕ} {θ : ℝ} (hn : 1 ≤ n)
    (hθ : θ ≤ 1 / (n : ℝ)) :
    ConcaveOn ℝ (Ioi (0 : ℝ)) (abreuGeneratorScaled n θ) := by
  rcases hθ.lt_or_eq with hlt | rfl
  · exact (strictConcaveOn_abreuGeneratorScaled hn hlt).concaveOn
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hn)
    have hinv_ne : (1 / (n : ℝ)) ≠ 0 := div_ne_zero one_ne_zero hn_pos.ne'
    have hlin : ∀ t ∈ Ioi (0 : ℝ), abreuGeneratorScaled n (1 / (n : ℝ)) t = (n : ℝ) * (t - 1) := by
      intro t ht
      rw [abreuGeneratorScaled_apply, abreuGenerator_of_ne_zero hinv_ne, one_div,
        Real.pow_rpow_inv_natCast ht.le (Nat.ne_of_gt (Nat.succ_le_iff.mp hn)), div_inv_eq_mul,
        mul_comm]
    refine ⟨convex_Ioi (0 : ℝ), fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hxy : a • x + b • y ∈ Ioi (0 : ℝ) := convex_Ioi (0 : ℝ) hx hy ha hb hab
    rw [hlin x hx, hlin y hy, hlin _ hxy]
    simp only [smul_eq_mul]
    nlinarith

/-- First-order tangent upper bound for `abreuGeneratorScaled n θ`: for `n ≥ 1`, `θ ≤ 1 / n`,
and `s, t > 0`,
`abreuGeneratorScaled n θ s - abreuGeneratorScaled n θ t ≤ n * t ^ (n * θ - 1) * (s - t)`. -/
theorem abreuGeneratorScaled_sub_le {n : ℕ} {θ s t : ℝ} (hn : 1 ≤ n)
    (hθ : θ ≤ 1 / (n : ℝ)) (hs : 0 < s) (ht : 0 < t) :
    abreuGeneratorScaled n θ s - abreuGeneratorScaled n θ t ≤
      (n : ℝ) * t ^ ((n : ℝ) * θ - 1) * (s - t) := by
  have hconv : StrongConvexOn (Ioi (0 : ℝ)) 0 (fun u ↦ -abreuGeneratorScaled n θ u) :=
    strongConvexOn_zero.mpr (concaveOn_abreuGeneratorScaled hn hθ).neg
  have hd :=
    (hasDerivAt_abreuGeneratorScaled (n := n) (θ := θ) ht).neg.hasFDerivAt.hasFDerivWithinAt
      (s := Ioi (0 : ℝ))
  have hle := hconv.add_add_le_of_hasFDerivWithinAt ht hs hd
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, zero_div, zero_mul,
    add_zero] at hle
  linarith

/-- Uniform upper growth bound for `abreuGenerator θ`: for every `n ≥ 1`, `θ ≤ 1 / n`, and `t > 0`,
`abreuGenerator θ t ≤ n * (t ^ (1 / n) - 1)`. -/
theorem abreuGenerator_le_mul_rpow_sub_one {n : ℕ} {θ t : ℝ} (hn : 1 ≤ n)
    (hθ : θ ≤ 1 / (n : ℝ)) (ht : 0 < t) :
    abreuGenerator θ t ≤ (n : ℝ) * (t ^ ((n : ℝ)⁻¹) - 1) := by
  have hs : 0 < t ^ ((n : ℝ)⁻¹) := Real.rpow_pos_of_pos ht _
  have hpow : (t ^ ((n : ℝ)⁻¹)) ^ n = t :=
    Real.rpow_inv_natCast_pow ht.le (Nat.ne_of_gt (Nat.succ_le_iff.mp hn))
  have h := abreuGeneratorScaled_sub_le hn hθ hs zero_lt_one
  rw [abreuGeneratorScaled_apply, abreuGeneratorScaled_apply, hpow, one_pow,
    abreuGenerator_one, sub_zero, Real.one_rpow, mul_one] at h
  exact h

end AbreuGenerator

/-! ### Section 2: SPD matrix determinant–trace and Abreu concavity inequalities -/

section MatrixInequalities

open scoped Matrix.Norms.Operator

/-- Determinant–trace AM–GM inequality for positive-semidefinite real `n × n` matrices (`n ≥ 1`):
`n * det(A) ^ (1 / n) ≤ tr(A)`. -/
theorem mul_det_rpow_le_trace {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hn : 1 ≤ n)
    (hA : A.PosSemidef) :
    (n : ℝ) * A.det ^ ((n : ℝ)⁻¹) ≤ A.trace := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hn)
  have htr_nn : 0 ≤ A.trace := by
    rw [show A.trace = ∑ i, hA.isHermitian.eigenvalues i by
      simpa using hA.isHermitian.trace_eq_sum_eigenvalues]
    exact Finset.sum_nonneg fun i _ ↦ hA.eigenvalues_nonneg i
  have hdet : A.det ≤ (A.trace / (n : ℝ)) ^ n := by
    simpa [Fintype.card_fin] using hA.det_le_trace_div_card_pow
  have hrpow : A.det ^ ((n : ℝ)⁻¹) ≤ A.trace / (n : ℝ) := by
    calc A.det ^ ((n : ℝ)⁻¹)
        ≤ ((A.trace / (n : ℝ)) ^ n) ^ ((n : ℝ)⁻¹) :=
          Real.rpow_le_rpow hA.det_nonneg hdet (inv_nonneg.mpr hn_pos.le)
      _ = A.trace / (n : ℝ) :=
          Real.pow_rpow_inv_natCast (div_nonneg htr_nn hn_pos.le)
            (Nat.ne_of_gt (Nat.succ_le_iff.mp hn))
  exact (le_div_iff₀' hn_pos).mp hrpow

/-- Trace upper bound for the Abreu generator of the determinant of a positive-definite real
`n × n` matrix (`n ≥ 1`, `θ ≤ 1 / n`): `abreuGenerator θ (det A) ≤ tr(A)`. -/
theorem abreuGenerator_det_le_trace {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {θ : ℝ}
    (hn : 1 ≤ n) (hA : A.PosDef) (hθ : θ ≤ 1 / (n : ℝ)) :
    abreuGenerator θ A.det ≤ A.trace := by
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have h1 := abreuGenerator_le_mul_rpow_sub_one hn hθ hA.det_pos
  have h2 := mul_det_rpow_le_trace hn hA.posSemidef
  linarith

/-- First-order concavity inequality for `A ↦ det(A) ^ (1 / n)` on positive-definite matrices:
`det(B) ^ (1 / n) - det(A) ^ (1 / n) ≤ n⁻¹ * det(A) ^ (1 / n - 1) * tr(adj(A) (B - A))`. -/
theorem det_rpow_sub_le_adjugate_trace {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hB : B.PosSemidef) :
    B.det ^ ((n : ℝ)⁻¹) - A.det ^ ((n : ℝ)⁻¹) ≤
      (n : ℝ)⁻¹ * A.det ^ ((n : ℝ)⁻¹ - 1) * (A.adjugate * (B - A)).trace := by
  set γ : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ (1 - t) • A + t • B
  set φ : ℝ → ℝ := fun t ↦ (γ t).det ^ ((n : ℝ)⁻¹)
  have hγ0 : γ 0 = A := by simp [γ]
  have hφ0 : φ 0 = A.det ^ ((n : ℝ)⁻¹) := by simp [φ, hγ0]
  have hγ_eq : γ = fun t ↦ A + t • (B - A) := by
    funext t
    simp only [γ, sub_smul, one_smul, smul_sub]
    abel
  have hγ_deriv : HasDerivAt γ (B - A) 0 := by
    rw [hγ_eq]
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const (B - A)).const_add A
    rwa [one_smul] at h
  have hdet_deriv : HasDerivAt (fun t ↦ (γ t).det) (A.adjugate * (B - A)).trace 0 := by
    have hcomp : HasDerivAt (fun t ↦ (γ t).det) (fderiv ℝ Matrix.det A (B - A)) 0 :=
      (Matrix.differentiable_det A).hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ_deriv hγ0.symm
    rwa [Matrix.fderiv_det_apply_adjugate A (B - A)] at hcomp
  have hφ_deriv : HasDerivAt φ
      ((n : ℝ)⁻¹ * A.det ^ ((n : ℝ)⁻¹ - 1) * (A.adjugate * (B - A)).trace) 0 :=
    (Real.hasDerivAt_rpow_const (p := (n : ℝ)⁻¹) (Or.inl hA.det_pos.ne')).comp_of_eq
      0 hdet_deriv (by simp [hγ0])
  have htend : Tendsto (slope φ 0) (𝓝[>] 0)
      (𝓝 ((n : ℝ)⁻¹ * A.det ^ ((n : ℝ)⁻¹ - 1) * (A.adjugate * (B - A)).trace)) :=
    (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hφ_deriv.hasDerivWithinAt
  have hslope : ∀ t ∈ Ioo (0 : ℝ) 1, B.det ^ ((n : ℝ)⁻¹) - A.det ^ ((n : ℝ)⁻¹) ≤ slope φ 0 t := by
    intro t ht
    have hconc := (Matrix.concaveOn_det_rpow (n := Fin n)).2 hA.posSemidef hB
      (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    simp only [Fintype.card_fin, smul_eq_mul] at hconc
    rw [slope_def_field, sub_zero, hφ0, le_div_iff₀ ht.1]
    change (B.det ^ ((n : ℝ)⁻¹) - A.det ^ ((n : ℝ)⁻¹)) * t ≤
      ((1 - t) • A + t • B).det ^ ((n : ℝ)⁻¹) - A.det ^ ((n : ℝ)⁻¹)
    linarith
  exact ge_of_tendsto htend (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) hslope)

/-- Abreu concavity inequality for positive-definite `n × n` matrices (`n ≥ 1`, `θ ≤ 1 / n`):
`abreuGenerator θ (det B) - abreuGenerator θ (det A) ≤ det(A) ^ (θ - 1) * tr(adj(A) (B - A))`. -/
theorem abreuGenerator_det_sub_le {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} {θ : ℝ}
    (hn : 1 ≤ n) (hA : A.PosDef) (hB : B.PosDef) (hθ : θ ≤ 1 / (n : ℝ)) :
    abreuGenerator θ B.det - abreuGenerator θ A.det ≤
      A.det ^ (θ - 1) * (A.adjugate * (B - A)).trace := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hn)
  have hn_ne : n ≠ 0 := Nat.ne_of_gt (Nat.succ_le_iff.mp hn)
  set s : ℝ := B.det ^ ((n : ℝ)⁻¹)
  set t : ℝ := A.det ^ ((n : ℝ)⁻¹)
  have hs : 0 < s := Real.rpow_pos_of_pos hB.det_pos _
  have ht : 0 < t := Real.rpow_pos_of_pos hA.det_pos _
  have h1 : abreuGenerator θ B.det - abreuGenerator θ A.det ≤
      (n : ℝ) * t ^ ((n : ℝ) * θ - 1) * (s - t) := by
    have := abreuGeneratorScaled_sub_le hn hθ hs ht
    rwa [abreuGeneratorScaled_apply, abreuGeneratorScaled_apply,
      Real.rpow_inv_natCast_pow hB.det_pos.le hn_ne,
      Real.rpow_inv_natCast_pow hA.det_pos.le hn_ne] at this
  have h2 := det_rpow_sub_le_adjugate_trace hA hB.posSemidef
  have hcoeff_pos : 0 ≤ (n : ℝ) * t ^ ((n : ℝ) * θ - 1) :=
    mul_nonneg hn_pos.le (Real.rpow_pos_of_pos ht _).le
  have hmul := mul_le_mul_of_nonneg_left h2 hcoeff_pos
  have hcoeff_eq :
      (n : ℝ) * t ^ ((n : ℝ) * θ - 1) * ((n : ℝ)⁻¹ * A.det ^ ((n : ℝ)⁻¹ - 1)) =
        A.det ^ (θ - 1) := by
    have hpow : t ^ ((n : ℝ) * θ - 1) = A.det ^ ((n : ℝ)⁻¹ * ((n : ℝ) * θ - 1)) := by
      rw [← Real.rpow_mul hA.det_pos.le]
    rw [hpow]
    calc (n : ℝ) * A.det ^ ((n : ℝ)⁻¹ * ((n : ℝ) * θ - 1)) *
            ((n : ℝ)⁻¹ * A.det ^ ((n : ℝ)⁻¹ - 1))
        = ((n : ℝ) * (n : ℝ)⁻¹) *
            (A.det ^ ((n : ℝ)⁻¹ * ((n : ℝ) * θ - 1)) * A.det ^ ((n : ℝ)⁻¹ - 1)) := by ring
      _ = A.det ^ ((n : ℝ)⁻¹ * ((n : ℝ) * θ - 1) + ((n : ℝ)⁻¹ - 1)) := by
          rw [mul_inv_cancel₀ hn_pos.ne', one_mul, Real.rpow_add hA.det_pos]
      _ = A.det ^ (θ - 1) := by
          congr 1
          field_simp [hn_pos.ne']
          ring
  calc abreuGenerator θ B.det - abreuGenerator θ A.det
      ≤ (n : ℝ) * t ^ ((n : ℝ) * θ - 1) * (s - t) := h1
    _ ≤ (n : ℝ) * t ^ ((n : ℝ) * θ - 1) *
          ((n : ℝ)⁻¹ * A.det ^ ((n : ℝ)⁻¹ - 1) * (A.adjugate * (B - A)).trace) := hmul
    _ = ((n : ℝ) * t ^ ((n : ℝ) * θ - 1) * ((n : ℝ)⁻¹ * A.det ^ ((n : ℝ)⁻¹ - 1))) *
          (A.adjugate * (B - A)).trace := by ring
    _ = A.det ^ (θ - 1) * (A.adjugate * (B - A)).trace := by rw [hcoeff_eq]

/-- Symmetric Abreu trace nonpositivity for pairs of positive-definite `n × n` matrices (`n ≥ 1`,
`θ ≤ 1 / n`):
`det(A) ^ (θ - 1) * tr(adj(A) (A - B)) + det(B) ^ (θ - 1) * tr(adj(B) (B - A)) ≤ 0`. -/
theorem abreu_symmetric_trace_nonpos {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} {θ : ℝ}
    (hn : 1 ≤ n) (hA : A.PosDef) (hB : B.PosDef) (hθ : θ ≤ 1 / (n : ℝ)) :
    A.det ^ (θ - 1) * (A.adjugate * (A - B)).trace +
      B.det ^ (θ - 1) * (B.adjugate * (B - A)).trace ≤ 0 := by
  have h1 := abreuGenerator_det_sub_le hn hA hB hθ
  have h2 := abreuGenerator_det_sub_le hn hB hA hθ
  have hneg1 : (A.adjugate * (B - A)).trace = -(A.adjugate * (A - B)).trace := by
    rw [show B - A = -(A - B) by abel, Matrix.mul_neg, Matrix.trace_neg]
  have hneg2 : (B.adjugate * (A - B)).trace = -(B.adjugate * (B - A)).trace := by
    rw [show A - B = -(B - A) by abel, Matrix.mul_neg, Matrix.trace_neg]
  rw [hneg1] at h1
  rw [hneg2] at h2
  linarith

end MatrixInequalities

/-! ### Section 3: Fourth-order chain-rule bound for `(mongeAmpereDet u) ^ (θ - 1)` -/

section FourthOrderBarrier

/-- Pointwise directional evaluation of the second Fréchet derivative as the derivative of the
first directional derivative. -/
private lemma fderiv_apply_fderiv_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {x : E} (hg : DifferentiableAt ℝ (fderiv ℝ g) x) (v w : E) :
    fderiv ℝ (fun y ↦ fderiv ℝ g y v) x w = fderiv ℝ (fderiv ℝ g) x w v := by
  have hcomp : HasFDerivAt (fun y ↦ fderiv ℝ g y v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ g) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x hg.hasFDerivAt
  simpa [ContinuousLinearMap.comp_apply] using congrArg (fun L : E →L[ℝ] ℝ ↦ L w) hcomp.fderiv

/-- A function that is `C²` at `x` is differentiable at every point in a neighborhood of `x`. -/
private lemma eventually_differentiableAt_of_contDiffAt_two
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E} (hf : ContDiffAt ℝ 2 f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
  (hf.eventually (by norm_num)).mono fun _ hy ↦ hy.differentiableAt two_ne_zero

/-- Product rule for first and second directional derivatives of a product of two `C²` scalar
functions. -/
private lemma fderiv_mul_and_second {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (v w : E) :
    fderiv ℝ (fun y ↦ f y * g y) x v = fderiv ℝ f x v * g x + f x * fderiv ℝ g x v ∧
    fderiv ℝ (fderiv ℝ (fun y ↦ f y * g y)) x w v =
      fderiv ℝ (fderiv ℝ f) x w v * g x + fderiv ℝ f x v * fderiv ℝ g x w +
        fderiv ℝ f x w * fderiv ℝ g x v + f x * fderiv ℝ (fderiv ℝ g) x w v := by
  have hf1 : DifferentiableAt ℝ f x := hf.differentiableAt two_ne_zero
  have hg1 : DifferentiableAt ℝ g x := hg.differentiableAt two_ne_zero
  have hfg2 : ContDiffAt ℝ 2 (fun y ↦ f y * g y) x := hf.mul hg
  have hfirst : ∀ᶠ y in 𝓝 x, fderiv ℝ (fun z ↦ f z * g z) y v =
      fderiv ℝ f y v * g y + f y * fderiv ℝ g y v := by
    filter_upwards [eventually_differentiableAt_of_contDiffAt_two hf,
      eventually_differentiableAt_of_contDiffAt_two hg] with y hfy hgy
    have hmul : HasFDerivAt (fun z ↦ f z * g z) (f y • fderiv ℝ g y + g y • fderiv ℝ f y) y :=
      hfy.hasFDerivAt.mul hgy.hasFDerivAt
    have := congrArg (fun L : E →L[ℝ] ℝ ↦ L v) hmul.fderiv
    simp only [add_apply, smul_apply, smul_eq_mul] at this
    linarith
  refine ⟨hfirst.self_of_nhds, ?_⟩
  have hfg_d2 : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ f y * g y)) x :=
    (hfg2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hf_d2 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hg_d2 : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hfv : HasFDerivAt (fun y ↦ fderiv ℝ f y v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x hf_d2.hasFDerivAt
  have hgv : HasFDerivAt (fun y ↦ fderiv ℝ g y v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ g) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x hg_d2.hasFDerivAt
  have hsum : HasFDerivAt (fun y ↦ fderiv ℝ f y v * g y + f y * fderiv ℝ g y v)
      ((fderiv ℝ f x v • fderiv ℝ g x +
          g x • ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ f) x))) +
        (f x • ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ g) x)) +
          fderiv ℝ g x v • fderiv ℝ f x)) x :=
    (hfv.mul hg1.hasFDerivAt).add (hf1.hasFDerivAt.mul hgv)
  have hsec := (hsum.congr_of_eventuallyEq hfirst).fderiv
  rw [← fderiv_apply_fderiv_eq hfg_d2 v w, hsec]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, smul_eq_mul]
  ring

/-- Induction bound on value, first derivative, and second derivative of a finite product of `C²`
scalar functions whose zeroth, first, and second directional derivatives are bounded by `M`. -/
private lemma finset_prod_c2_bounds {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → E → ℝ) {x : E} {M : ℝ} (hM : 0 ≤ M)
    (hcd : ∀ r ∈ s, ContDiffAt ℝ 2 (f r) x) (v w : E)
    (hb0 : ∀ r ∈ s, |f r x| ≤ M)
    (hb1v : ∀ r ∈ s, |fderiv ℝ (f r) x v| ≤ M)
    (hb1w : ∀ r ∈ s, |fderiv ℝ (f r) x w| ≤ M)
    (hb2 : ∀ r ∈ s, |fderiv ℝ (fderiv ℝ (f r)) x w v| ≤ M) :
    ContDiffAt ℝ 2 (fun y ↦ ∏ r ∈ s, f r y) x ∧
    |∏ r ∈ s, f r x| ≤ M ^ s.card ∧
    |fderiv ℝ (fun y ↦ ∏ r ∈ s, f r y) x v| ≤ (s.card : ℝ) * M ^ s.card ∧
    |fderiv ℝ (fun y ↦ ∏ r ∈ s, f r y) x w| ≤ (s.card : ℝ) * M ^ s.card ∧
    |fderiv ℝ (fderiv ℝ (fun y ↦ ∏ r ∈ s, f r y)) x w v| ≤ (s.card : ℝ) ^ 2 * M ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero, Nat.cast_zero, zero_mul]
    have hd1 : fderiv ℝ (fun _ : E ↦ (1 : ℝ)) = 0 := funext fun _ ↦ fderiv_const_apply 1
    have hd2 : fderiv ℝ (fderiv ℝ (fun _ : E ↦ (1 : ℝ))) x = 0 := by
      rw [hd1]; exact fderiv_const_apply 0
    refine ⟨contDiffAt_const, by norm_num, ?_, ?_, ?_⟩
    · simp [fderiv_const_apply]
    · simp [fderiv_const_apply]
    · rw [hd2]; simp
  | @insert a s ha ih =>
    have hmem : ∀ r ∈ s, r ∈ insert a s := fun r hr ↦ Finset.mem_insert_of_mem hr
    obtain ⟨hcd_s, h0_s, h1v_s, h1w_s, h2_s⟩ := ih
      (fun r hr ↦ hcd r (hmem r hr)) (fun r hr ↦ hb0 r (hmem r hr))
      (fun r hr ↦ hb1v r (hmem r hr)) (fun r hr ↦ hb1w r (hmem r hr))
      (fun r hr ↦ hb2 r (hmem r hr))
    have hcd_a : ContDiffAt ℝ 2 (f a) x := hcd a (Finset.mem_insert_self a s)
    have h0_a : |f a x| ≤ M := hb0 a (Finset.mem_insert_self a s)
    have h1v_a : |fderiv ℝ (f a) x v| ≤ M := hb1v a (Finset.mem_insert_self a s)
    have h1w_a : |fderiv ℝ (f a) x w| ≤ M := hb1w a (Finset.mem_insert_self a s)
    have h2_a : |fderiv ℝ (fderiv ℝ (f a)) x w v| ≤ M := hb2 a (Finset.mem_insert_self a s)
    have hfun : (fun y ↦ ∏ r ∈ insert a s, f r y) = fun y ↦ f a y * ∏ r ∈ s, f r y := by
      funext y; exact Finset.prod_insert ha
    rw [hfun, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one, pow_succ']
    obtain ⟨hdv, hd2⟩ := fderiv_mul_and_second hcd_a hcd_s v w
    obtain ⟨hdw, _⟩ := fderiv_mul_and_second hcd_a hcd_s w v
    refine ⟨hcd_a.mul hcd_s, ?_, ?_, ?_, ?_⟩
    · rw [Finset.prod_insert ha, abs_mul]
      exact mul_le_mul h0_a h0_s (abs_nonneg _) hM
    · rw [hdv]
      calc |fderiv ℝ (f a) x v * (∏ r ∈ s, f r x) + f a x * fderiv ℝ (fun y ↦ ∏ r ∈ s, f r y) x v|
          ≤ |fderiv ℝ (f a) x v| * |∏ r ∈ s, f r x| +
              |f a x| * |fderiv ℝ (fun y ↦ ∏ r ∈ s, f r y) x v| := by
            simpa only [abs_mul] using abs_add_le
              (fderiv ℝ (f a) x v * (∏ r ∈ s, f r x))
              (f a x * fderiv ℝ (fun y ↦ ∏ r ∈ s, f r y) x v)
        _ ≤ M * M ^ s.card + M * ((s.card : ℝ) * M ^ s.card) :=
            add_le_add (mul_le_mul h1v_a h0_s (abs_nonneg _) hM)
              (mul_le_mul h0_a h1v_s (abs_nonneg _) hM)
        _ = ((s.card : ℝ) + 1) * (M * M ^ s.card) := by ring
    · rw [hdw]
      calc |fderiv ℝ (f a) x w * (∏ r ∈ s, f r x) + f a x * fderiv ℝ (fun y ↦ ∏ r ∈ s, f r y) x w|
          ≤ |fderiv ℝ (f a) x w| * |∏ r ∈ s, f r x| +
              |f a x| * |fderiv ℝ (fun y ↦ ∏ r ∈ s, f r y) x w| := by
            simpa only [abs_mul] using abs_add_le
              (fderiv ℝ (f a) x w * (∏ r ∈ s, f r x))
              (f a x * fderiv ℝ (fun y ↦ ∏ r ∈ s, f r y) x w)
        _ ≤ M * M ^ s.card + M * ((s.card : ℝ) * M ^ s.card) :=
            add_le_add (mul_le_mul h1w_a h0_s (abs_nonneg _) hM)
              (mul_le_mul h0_a h1w_s (abs_nonneg _) hM)
        _ = ((s.card : ℝ) + 1) * (M * M ^ s.card) := by ring
    · rw [hd2]
      have htri :
          |fderiv ℝ (fderiv ℝ (f a)) x w v * (∏ r ∈ s, f r x) +
              fderiv ℝ (f a) x v * fderiv ℝ (fun y ↦ ∏ r ∈ s, f r y) x w +
              fderiv ℝ (f a) x w * fderiv ℝ (fun y ↦ ∏ r ∈ s, f r y) x v +
              f a x * fderiv ℝ (fderiv ℝ (fun y ↦ ∏ r ∈ s, f r y)) x w v| ≤
            |fderiv ℝ (fderiv ℝ (f a)) x w v| * |∏ r ∈ s, f r x| +
              |fderiv ℝ (f a) x v| * |fderiv ℝ (fun y ↦ ∏ r ∈ s, f r y) x w| +
              |fderiv ℝ (f a) x w| * |fderiv ℝ (fun y ↦ ∏ r ∈ s, f r y) x v| +
              |f a x| * |fderiv ℝ (fderiv ℝ (fun y ↦ ∏ r ∈ s, f r y)) x w v| := by
        have h1 := abs_add_le
          (fderiv ℝ (fderiv ℝ (f a)) x w v * (∏ r ∈ s, f r x) +
            fderiv ℝ (f a) x v * fderiv ℝ (fun y ↦ ∏ r ∈ s, f r y) x w +
            fderiv ℝ (f a) x w * fderiv ℝ (fun y ↦ ∏ r ∈ s, f r y) x v)
          (f a x * fderiv ℝ (fderiv ℝ (fun y ↦ ∏ r ∈ s, f r y)) x w v)
        have h2 := abs_add_le
          (fderiv ℝ (fderiv ℝ (f a)) x w v * (∏ r ∈ s, f r x) +
            fderiv ℝ (f a) x v * fderiv ℝ (fun y ↦ ∏ r ∈ s, f r y) x w)
          (fderiv ℝ (f a) x w * fderiv ℝ (fun y ↦ ∏ r ∈ s, f r y) x v)
        have h3 := abs_add_le
          (fderiv ℝ (fderiv ℝ (f a)) x w v * (∏ r ∈ s, f r x))
          (fderiv ℝ (f a) x v * fderiv ℝ (fun y ↦ ∏ r ∈ s, f r y) x w)
        simp only [abs_mul] at h1 h2 h3
        linarith
      have hterm1 : |fderiv ℝ (fderiv ℝ (f a)) x w v| * |∏ r ∈ s, f r x| ≤ M * M ^ s.card :=
        mul_le_mul h2_a h0_s (abs_nonneg _) hM
      have hterm2 : |fderiv ℝ (f a) x v| * |fderiv ℝ (fun y ↦ ∏ r ∈ s, f r y) x w| ≤
          M * ((s.card : ℝ) * M ^ s.card) :=
        mul_le_mul h1v_a h1w_s (abs_nonneg _) hM
      have hterm3 : |fderiv ℝ (f a) x w| * |fderiv ℝ (fun y ↦ ∏ r ∈ s, f r y) x v| ≤
          M * ((s.card : ℝ) * M ^ s.card) :=
        mul_le_mul h1w_a h1v_s (abs_nonneg _) hM
      have hterm4 : |f a x| * |fderiv ℝ (fderiv ℝ (fun y ↦ ∏ r ∈ s, f r y)) x w v| ≤
          M * ((s.card : ℝ) ^ 2 * M ^ s.card) :=
        mul_le_mul h0_a h2_s (abs_nonneg _) hM
      linarith

/-- Regularity and zeroth/first/second directional derivative bounds for each entry of
`mongeAmpereHessian u` at a `C⁴` point `x`. -/
private lemma hessian_entry_c2_bounds {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {M : ℝ} (hu : ContDiffAt ℝ 4 u x)
    (hM : ∀ m ≤ 4, ‖iteratedFDeriv ℝ m u x‖ ≤ M) (i j a b : Fin n) :
    ContDiffAt ℝ 2 (fun y ↦ mongeAmpereHessian u y i j) x ∧
    |mongeAmpereHessian u x i j| ≤ M ∧
    |fderiv ℝ (fun y ↦ mongeAmpereHessian u y i j) x (EuclideanSpace.single a 1)| ≤ M ∧
    |fderiv ℝ (fderiv ℝ (fun y ↦ mongeAmpereHessian u y i j)) x
        (EuclideanSpace.single b 1) (EuclideanSpace.single a 1)| ≤ M := by
  let ei : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
  let ej : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j 1
  let ea : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single a 1
  let eb : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single b 1
  have hei : ‖ei‖ = 1 := by simp [ei]
  have hej : ‖ej‖ = 1 := by simp [ej]
  have hea : ‖ea‖ = 1 := by simp [ea]
  have heb : ‖eb‖ = 1 := by simp [eb]
  have hfun : (fun y ↦ mongeAmpereHessian u y i j) =
      fun y ↦ iteratedFDeriv ℝ 2 u y ![ei, ej] := by
    funext y
    rw [mongeAmpereHessian_apply, iteratedFDeriv_two_apply]
    rfl
  have hcd2 : ContDiffAt ℝ 2 (iteratedFDeriv ℝ 2 u) x := by
    have h4 : ContDiffAt ℝ (2 + 2 : ℕ) u x := by simpa using hu
    exact h4.iteratedFDeriv_right (m := 2) le_rfl
  have hcd_entry : ContDiffAt ℝ 2 (fun y ↦ mongeAmpereHessian u y i j) x := by
    rw [hfun]
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin n)) ℝ
      ![ei, ej]).contDiff.contDiffAt.comp x hcd2
  have hcd3 : ContDiffAt ℝ 1 (iteratedFDeriv ℝ 3 u) x := by
    have h4 : ContDiffAt ℝ (1 + 3 : ℕ) u x := by simpa using hu
    exact h4.iteratedFDeriv_right (m := 1) le_rfl
  have hfirst_ev : (fun y ↦ fderiv ℝ (fun z ↦ mongeAmpereHessian u z i j) y ea) =ᶠ[𝓝 x]
      fun y ↦ iteratedFDeriv ℝ 3 u y ![ea, ei, ej] := by
    filter_upwards [eventually_differentiableAt_of_contDiffAt_two hcd2] with y hy
    rw [hfun]
    have htail : Fin.tail ![ea, ei, ej] = ![ei, ej] := by
      ext k; fin_cases k <;> rfl
    simpa [htail] using (hy.iteratedFDeriv_succ_apply_left' (m := ![ea, ei, ej])).symm
  have hsecond :
      fderiv ℝ (fderiv ℝ (fun y ↦ mongeAmpereHessian u y i j)) x eb ea =
        iteratedFDeriv ℝ 4 u x ![eb, ea, ei, ej] := by
    have hd_entry : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ mongeAmpereHessian u y i j)) x :=
      (hcd_entry.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    rw [← fderiv_apply_fderiv_eq hd_entry ea eb, hfirst_ev.fderiv_eq]
    have htail : Fin.tail ![eb, ea, ei, ej] = ![ea, ei, ej] := by
      ext k; fin_cases k <;> rfl
    have hd3 : DifferentiableAt ℝ (iteratedFDeriv ℝ 3 u) x := hcd3.differentiableAt one_ne_zero
    simpa [htail] using (hd3.iteratedFDeriv_succ_apply_left' (m := ![eb, ea, ei, ej])).symm
  refine ⟨hcd_entry, ?_, ?_, ?_⟩
  · have hx0 : mongeAmpereHessian u x i j = iteratedFDeriv ℝ 2 u x ![ei, ej] := congrFun hfun x
    rw [hx0]
    calc |iteratedFDeriv ℝ 2 u x ![ei, ej]|
        ≤ ‖iteratedFDeriv ℝ 2 u x‖ * ∏ k : Fin 2, ‖(![ei, ej] : Fin 2 → _) k‖ :=
          (iteratedFDeriv ℝ 2 u x).le_opNorm _
      _ = ‖iteratedFDeriv ℝ 2 u x‖ := by simp [Fin.prod_univ_two, hei, hej]
      _ ≤ M := hM 2 (by omega)
  · have hx1 : fderiv ℝ (fun y ↦ mongeAmpereHessian u y i j) x ea =
        iteratedFDeriv ℝ 3 u x ![ea, ei, ej] := hfirst_ev.self_of_nhds
    change |fderiv ℝ (fun y ↦ mongeAmpereHessian u y i j) x ea| ≤ M
    rw [hx1]
    calc |iteratedFDeriv ℝ 3 u x ![ea, ei, ej]|
        ≤ ‖iteratedFDeriv ℝ 3 u x‖ * ∏ k : Fin 3, ‖(![ea, ei, ej] : Fin 3 → _) k‖ :=
          (iteratedFDeriv ℝ 3 u x).le_opNorm _
      _ = ‖iteratedFDeriv ℝ 3 u x‖ := by simp [Fin.prod_univ_three, hea, hei, hej]
      _ ≤ M := hM 3 (by omega)
  · rw [hsecond]
    calc |iteratedFDeriv ℝ 4 u x ![eb, ea, ei, ej]|
        ≤ ‖iteratedFDeriv ℝ 4 u x‖ * ∏ k : Fin 4, ‖(![eb, ea, ei, ej] : Fin 4 → _) k‖ :=
          (iteratedFDeriv ℝ 4 u x).le_opNorm _
      _ = ‖iteratedFDeriv ℝ 4 u x‖ := by simp [Fin.prod_univ_four, heb, hea, hei, hej]
      _ ≤ M := hM 4 le_rfl

/-- Regularity and zeroth/first/second directional derivative bounds for `mongeAmpereDet u` at a
`C⁴` point `x`. -/
private lemma mongeAmpereDet_c2_bounds {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {M : ℝ} (hu : ContDiffAt ℝ 4 u x)
    (hM : ∀ m ≤ 4, ‖iteratedFDeriv ℝ m u x‖ ≤ M) (a b : Fin n) :
    ContDiffAt ℝ 2 (mongeAmpereDet u) x ∧
    |mongeAmpereDet u x| ≤ (n.factorial : ℝ) * M ^ n ∧
    |fderiv ℝ (mongeAmpereDet u) x (EuclideanSpace.single a 1)| ≤
      (n.factorial : ℝ) * (n : ℝ) * M ^ n ∧
    |fderiv ℝ (mongeAmpereDet u) x (EuclideanSpace.single b 1)| ≤
      (n.factorial : ℝ) * (n : ℝ) * M ^ n ∧
    |fderiv ℝ (fderiv ℝ (mongeAmpereDet u)) x
        (EuclideanSpace.single b 1) (EuclideanSpace.single a 1)| ≤
      (n.factorial : ℝ) * (n : ℝ) ^ 2 * M ^ n := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by omega))
  let ea : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single a 1
  let eb : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single b 1
  let term : Equiv.Perm (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ := fun σ y ↦
    (Equiv.Perm.sign σ : ℝ) * ∏ r : Fin n, mongeAmpereHessian u y (σ r) r
  have hdet_eq : mongeAmpereDet u = fun y ↦ ∑ σ : Equiv.Perm (Fin n), term σ y := by
    funext y
    rw [← det_mongeAmpereHessian, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp [term, Units.smul_def, zsmul_eq_mul]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      ContDiffAt ℝ 2 (term σ) x ∧
      |term σ x| ≤ M ^ n ∧
      |fderiv ℝ (term σ) x ea| ≤ (n : ℝ) * M ^ n ∧
      |fderiv ℝ (term σ) x eb| ≤ (n : ℝ) * M ^ n ∧
      |fderiv ℝ (fderiv ℝ (term σ)) x eb ea| ≤ (n : ℝ) ^ 2 * M ^ n := fun σ ↦ by
    let P : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ∏ r : Fin n, mongeAmpereHessian u y (σ r) r
    have hprod := finset_prod_c2_bounds Finset.univ
      (fun r y ↦ mongeAmpereHessian u y (σ r) r) hM0
      (fun r _ ↦ (hessian_entry_c2_bounds hu hM (σ r) r a b).1) ea eb
      (fun r _ ↦ (hessian_entry_c2_bounds hu hM (σ r) r a b).2.1)
      (fun r _ ↦ (hessian_entry_c2_bounds hu hM (σ r) r a b).2.2.1)
      (fun r _ ↦ (hessian_entry_c2_bounds hu hM (σ r) r b a).2.2.1)
      (fun r _ ↦ (hessian_entry_c2_bounds hu hM (σ r) r a b).2.2.2)
    have hcard : (Finset.univ : Finset (Fin n)).card = n := Finset.card_fin n
    rw [hcard] at hprod
    have hsign_abs : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    have hcd_σ : ContDiffAt ℝ 2 (term σ) x := contDiffAt_const.mul hprod.1
    have hd1_σ : ∀ v : EuclideanSpace ℝ (Fin n),
        fderiv ℝ (term σ) x v = (Equiv.Perm.sign σ : ℝ) * fderiv ℝ P x v := fun v ↦ by
      have h1 : HasFDerivAt (term σ) ((Equiv.Perm.sign σ : ℝ) • fderiv ℝ P x) x :=
        (hprod.1.differentiableAt two_ne_zero).hasFDerivAt.const_mul (Equiv.Perm.sign σ : ℝ)
      simpa [smul_apply, smul_eq_mul] using
        congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L v) h1.fderiv
    have hd2_σ :
        fderiv ℝ (fderiv ℝ (term σ)) x eb ea =
          (Equiv.Perm.sign σ : ℝ) * fderiv ℝ (fderiv ℝ P) x eb ea := by
      have hev : fderiv ℝ (term σ) =ᶠ[𝓝 x]
          fun y ↦ (Equiv.Perm.sign σ : ℝ) • fderiv ℝ P y := by
        filter_upwards [eventually_differentiableAt_of_contDiffAt_two hprod.1] with y hy
        exact (hy.hasFDerivAt.const_mul (Equiv.Perm.sign σ : ℝ)).fderiv
      have hdP : DifferentiableAt ℝ (fderiv ℝ P) x :=
        (hprod.1.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
      have h2 : HasFDerivAt (fun y ↦ (Equiv.Perm.sign σ : ℝ) • fderiv ℝ P y)
          ((Equiv.Perm.sign σ : ℝ) • fderiv ℝ (fderiv ℝ P) x) x :=
        hdP.hasFDerivAt.const_smul (Equiv.Perm.sign σ : ℝ)
      rw [hev.fderiv_eq, h2.fderiv]
      simp [smul_apply, smul_eq_mul]
    refine ⟨hcd_σ, ?_, ?_, ?_, ?_⟩
    · simp only [term, abs_mul, hsign_abs, one_mul]; exact hprod.2.1
    · rw [hd1_σ, abs_mul, hsign_abs, one_mul]; exact hprod.2.2.1
    · rw [hd1_σ, abs_mul, hsign_abs, one_mul]; exact hprod.2.2.2.1
    · rw [hd2_σ, abs_mul, hsign_abs, one_mul]; exact hprod.2.2.2.2
  have hcd_det : ContDiffAt ℝ 2 (mongeAmpereDet u) x := by
    rw [hdet_eq]
    exact ContDiffAt.sum fun σ _ ↦ (hterm σ).1
  have hd1_sum : ∀ v : EuclideanSpace ℝ (Fin n),
      fderiv ℝ (mongeAmpereDet u) x v = ∑ σ : Equiv.Perm (Fin n), fderiv ℝ (term σ) x v := by
    intro v
    rw [hdet_eq]
    have h1 := fderiv_fun_sum (u := Finset.univ)
      (fun σ _ ↦ (hterm σ).1.differentiableAt two_ne_zero)
    simpa [sum_apply] using
      congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L v) h1
  have hd2_sum :
      fderiv ℝ (fderiv ℝ (mongeAmpereDet u)) x eb ea =
        ∑ σ : Equiv.Perm (Fin n), fderiv ℝ (fderiv ℝ (term σ)) x eb ea := by
    have hev : fderiv ℝ (mongeAmpereDet u) =ᶠ[𝓝 x]
        fun y ↦ ∑ σ : Equiv.Perm (Fin n), fderiv ℝ (term σ) y := by
      have hall : ∀ᶠ y in 𝓝 x, ∀ σ : Equiv.Perm (Fin n), DifferentiableAt ℝ (term σ) y :=
        Filter.eventually_all.mpr fun σ ↦ eventually_differentiableAt_of_contDiffAt_two (hterm σ).1
      filter_upwards [hall] with y hy
      rw [hdet_eq]
      exact fderiv_fun_sum fun σ _ ↦ hy σ
    rw [hev.fderiv_eq, fderiv_fun_sum fun σ _ ↦
      ((hterm σ).1.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero]
    simp
  refine ⟨hcd_det, ?_, ?_, ?_, ?_⟩
  · rw [hdet_eq]
    calc |∑ σ : Equiv.Perm (Fin n), term σ x|
        ≤ ∑ σ : Equiv.Perm (Fin n), |term σ x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _σ : Equiv.Perm (Fin n), M ^ n := Finset.sum_le_sum fun σ _ ↦ (hterm σ).2.1
      _ = (n.factorial : ℝ) * M ^ n := by simp [Fintype.card_perm, Fintype.card_fin]
  · rw [hd1_sum]
    calc |∑ σ : Equiv.Perm (Fin n), fderiv ℝ (term σ) x ea|
        ≤ ∑ σ : Equiv.Perm (Fin n), |fderiv ℝ (term σ) x ea| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _σ : Equiv.Perm (Fin n), (n : ℝ) * M ^ n :=
          Finset.sum_le_sum fun σ _ ↦ (hterm σ).2.2.1
      _ = (n.factorial : ℝ) * (n : ℝ) * M ^ n := by
          simp [Fintype.card_perm, Fintype.card_fin, mul_assoc]
  · rw [hd1_sum]
    calc |∑ σ : Equiv.Perm (Fin n), fderiv ℝ (term σ) x eb|
        ≤ ∑ σ : Equiv.Perm (Fin n), |fderiv ℝ (term σ) x eb| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _σ : Equiv.Perm (Fin n), (n : ℝ) * M ^ n :=
          Finset.sum_le_sum fun σ _ ↦ (hterm σ).2.2.2.1
      _ = (n.factorial : ℝ) * (n : ℝ) * M ^ n := by
          simp [Fintype.card_perm, Fintype.card_fin, mul_assoc]
  · rw [hd2_sum]
    calc |∑ σ : Equiv.Perm (Fin n), fderiv ℝ (fderiv ℝ (term σ)) x eb ea|
        ≤ ∑ σ : Equiv.Perm (Fin n), |fderiv ℝ (fderiv ℝ (term σ)) x eb ea| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _σ : Equiv.Perm (Fin n), (n : ℝ) ^ 2 * M ^ n :=
          Finset.sum_le_sum fun σ _ ↦ (hterm σ).2.2.2.2
      _ = (n.factorial : ℝ) * (n : ℝ) ^ 2 * M ^ n := by
          simp [Fintype.card_perm, Fintype.card_fin, mul_assoc]

/-- Entrywise bound `|mongeAmpereCofactor u x i j| ≤ n! * M ^ (n - 1)` from entrywise Hessian
bound `M`. -/
private lemma abs_mongeAmpereCofactor_entry_le {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {M : ℝ}
    (hH : ∀ p q : Fin n, |mongeAmpereHessian u x p q| ≤ M) (i j : Fin n) :
    |mongeAmpereCofactor u x i j| ≤ (n.factorial : ℝ) * M ^ (n - 1) := by
  rw [mongeAmpereCofactor_apply, Matrix.adjugate_apply, Matrix.det_apply]
  calc |∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) •
          ∏ r : Fin n, (mongeAmpereHessian u x).updateRow j (Pi.single i 1) (σ r) r|
      ≤ ∑ σ : Equiv.Perm (Fin n), |(Equiv.Perm.sign σ : ℤ) •
          ∏ r : Fin n, (mongeAmpereHessian u x).updateRow j (Pi.single i 1) (σ r) r| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), M ^ (n - 1) := by
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        have hsign : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [zsmul_eq_mul, abs_mul, hsign, one_mul, Finset.abs_prod]
        let r₀ : Fin n := σ.symm j
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
        have hr₀ : |(mongeAmpereHessian u x).updateRow j (Pi.single i 1) (σ r₀) r₀| ≤ 1 := by
          rw [show σ r₀ = j from Equiv.apply_symm_apply σ j, Matrix.updateRow_self]
          by_cases hri : r₀ = i
          · subst hri; simp
          · simp [Pi.single_eq_of_ne hri]
        have hrest :
            ∏ r ∈ Finset.univ.erase r₀,
                |(mongeAmpereHessian u x).updateRow j (Pi.single i 1) (σ r) r| ≤
              M ^ (n - 1) := by
          have hle :
              ∏ r ∈ Finset.univ.erase r₀,
                  |(mongeAmpereHessian u x).updateRow j (Pi.single i 1) (σ r) r| ≤
                ∏ _r ∈ Finset.univ.erase r₀, M := by
            apply Finset.prod_le_prod₀
            · intro _ _
              exact abs_nonneg _
            · intro r hr
              have hne : σ r ≠ j := fun heq ↦ (Finset.mem_erase.mp hr).1 (by simp [r₀, ← heq])
              rw [Matrix.updateRow_ne hne]
              exact hH (σ r) r
          simpa [Finset.card_erase_of_mem] using hle
        calc |(mongeAmpereHessian u x).updateRow j (Pi.single i 1) (σ r₀) r₀| *
              ∏ r ∈ Finset.univ.erase r₀,
                |(mongeAmpereHessian u x).updateRow j (Pi.single i 1) (σ r) r|
            ≤ 1 * M ^ (n - 1) := mul_le_mul hr₀ hrest (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
              zero_le_one
          _ = M ^ (n - 1) := one_mul _
    _ = (n.factorial : ℝ) * M ^ (n - 1) := by simp [Fintype.card_perm, Fintype.card_fin]

/-- Second directional derivative chain rule for `y ↦ (g y) ^ (θ - 1)` when `g` is `C²` at `x`
with `g x > 0`. -/
private lemma fderiv_second_rpow_sub_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {x : E} {θ : ℝ} (hg : ContDiffAt ℝ 2 g x) (hgpos : 0 < g x) (v w : E) :
    fderiv ℝ (fderiv ℝ (fun y ↦ (g y) ^ (θ - 1))) x w v =
      (θ - 1) * (θ - 2) * (g x) ^ (θ - 3) * fderiv ℝ g x w * fderiv ℝ g x v +
        (θ - 1) * (g x) ^ (θ - 2) * fderiv ℝ (fderiv ℝ g) x w v := by
  have hg_pos_ev : ∀ᶠ y in 𝓝 x, 0 < g y := hg.continuousAt.eventually (isOpen_Ioi.mem_nhds hgpos)
  have hcomp_cd : ContDiffAt ℝ 2 (fun y ↦ (g y) ^ (θ - 1)) x := hg.rpow_const_of_ne hgpos.ne'
  have hfirst_ev : (fun y ↦ fderiv ℝ (fun z ↦ (g z) ^ (θ - 1)) y v) =ᶠ[𝓝 x]
      fun y ↦ ((θ - 1) * (g y) ^ (θ - 2)) * fderiv ℝ g y v := by
    filter_upwards [hg_pos_ev, eventually_differentiableAt_of_contDiffAt_two hg] with y hy hdy
    have hcomp : HasFDerivAt (fun z ↦ (g z) ^ (θ - 1))
        (((θ - 1) * (g y) ^ (θ - 2)) • fderiv ℝ g y) y :=
      (hasDerivAt_rpow_sub_one (θ := θ) hy).comp_hasFDerivAt y hdy.hasFDerivAt
    have := congrArg (fun L : E →L[ℝ] ℝ ↦ L v) hcomp.fderiv
    simpa [smul_apply, smul_eq_mul] using this
  have hfg_d2 : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ (g y) ^ (θ - 1))) x :=
    (hcomp_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hg_d2 : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hgv : HasFDerivAt (fun y ↦ fderiv ℝ g y v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ g) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x hg_d2.hasFDerivAt
  have hcoeff : HasFDerivAt (fun y ↦ (θ - 1) * (g y) ^ (θ - 2))
      (((θ - 1) * (θ - 2) * (g x) ^ (θ - 3)) • fderiv ℝ g x) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (θ - 1) * t ^ (θ - 2))
        ((θ - 1) * (θ - 2) * (g x) ^ (θ - 3)) (g x) := by
      have h := Real.hasDerivAt_rpow_const (p := θ - 2) (Or.inl hgpos.ne')
      have hexp : θ - 2 - 1 = θ - 3 := by ring
      have h' : HasDerivAt (fun t : ℝ ↦ t ^ (θ - 2)) ((θ - 2) * (g x) ^ (θ - 3)) (g x) := by
        rwa [hexp] at h
      have h'' := h'.const_mul (θ - 1)
      rwa [← mul_assoc] at h''
    exact h1.comp_hasFDerivAt x (hg.differentiableAt two_ne_zero).hasFDerivAt
  have hmul := (hcoeff.mul hgv).congr_of_eventuallyEq hfirst_ev
  rw [← fderiv_apply_fderiv_eq hfg_d2 v w, hmul.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, smul_eq_mul]
  ring

/-- Explicit fourth-order chain-rule bound for the linearized Monge–Ampère cofactor operator acting
on `y ↦ (mongeAmpereDet u y) ^ (θ - 1)` at a `C⁴` point `x` where `mongeAmpereHessian u x` is
positive definite, `‖iteratedFDeriv ℝ m u x‖ ≤ M` for all `m ≤ 4`, and `0 ≤ θ ≤ 1`. -/
theorem abs_nonDivergenceOp_cofactor_det_rpow_le {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {M θ : ℝ} (hu : ContDiffAt ℝ 4 u x)
    (hH : (mongeAmpereHessian u x).PosDef)
    (hM : ∀ m ≤ 4, ‖iteratedFDeriv ℝ m u x‖ ≤ M) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    |nonDivergenceOp (mongeAmpereCofactor u) 0 0
        (fun y ↦ (mongeAmpereDet u y) ^ (θ - 1)) x| ≤
      (3 * (n : ℝ) ^ 4 * (n.factorial : ℝ) ^ 3 * M ^ (3 * n - 1)) *
        (mongeAmpereDet u x) ^ (θ - 3) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by omega))
  have hdet_pos : 0 < mongeAmpereDet u x := by
    rw [← det_mongeAmpereHessian]; exact hH.det_pos
  have hθ_1 : |θ - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hθ_2 : |θ - 2| ≤ 2 := by rw [abs_le]; constructor <;> linarith
  have hpow_pos : 0 < (mongeAmpereDet u x) ^ (θ - 3) := Real.rpow_pos_of_pos hdet_pos _
  have hpow_split : (mongeAmpereDet u x) ^ (θ - 2) =
      (mongeAmpereDet u x) ^ (θ - 3) * mongeAmpereDet u x := by
    rw [← Real.rpow_add_one hdet_pos.ne']
    congr 1; ring
  have hH_entry : ∀ p q : Fin n, |mongeAmpereHessian u x p q| ≤ M := fun p q ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | _
    · exact p.elim0
    · exact (hessian_entry_c2_bounds hu hM p q p q).2.1
  have hterm_bound : ∀ i j : Fin n,
      |fderiv ℝ (fderiv ℝ (fun y ↦ (mongeAmpereDet u y) ^ (θ - 1))) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤
        3 * ((n.factorial : ℝ) * (n : ℝ) * M ^ n) ^ 2 * (mongeAmpereDet u x) ^ (θ - 3) := by
    intro i j
    obtain ⟨hcdD, hD0, hDj, hDi, hDij⟩ := mongeAmpereDet_c2_bounds hu hM j i
    rw [fderiv_second_rpow_sub_one hcdD hdet_pos (EuclideanSpace.single j 1)
      (EuclideanSpace.single i 1), hpow_split]
    have hD0' : mongeAmpereDet u x ≤ (n.factorial : ℝ) * M ^ n := by
      rwa [abs_of_pos hdet_pos] at hD0
    have h1 : |(θ - 1) * (θ - 2) * (mongeAmpereDet u x) ^ (θ - 3) *
        fderiv ℝ (mongeAmpereDet u) x (EuclideanSpace.single i 1) *
        fderiv ℝ (mongeAmpereDet u) x (EuclideanSpace.single j 1)| ≤
        2 * ((n.factorial : ℝ) * (n : ℝ) * M ^ n) ^ 2 * (mongeAmpereDet u x) ^ (θ - 3) := by
      simp only [abs_mul, abs_of_pos hpow_pos]
      have ha : |θ - 1| * |θ - 2| ≤ 1 * 2 := mul_le_mul hθ_1 hθ_2 (abs_nonneg _) zero_le_one
      have hb : |fderiv ℝ (mongeAmpereDet u) x (EuclideanSpace.single i 1)| *
          |fderiv ℝ (mongeAmpereDet u) x (EuclideanSpace.single j 1)| ≤
          ((n.factorial : ℝ) * (n : ℝ) * M ^ n) ^ 2 := by
        rw [sq]
        exact mul_le_mul hDi hDj (abs_nonneg _) (by positivity)
      have hc : |θ - 1| * |θ - 2| * (mongeAmpereDet u x) ^ (θ - 3) *
          |fderiv ℝ (mongeAmpereDet u) x (EuclideanSpace.single i 1)| *
          |fderiv ℝ (mongeAmpereDet u) x (EuclideanSpace.single j 1)| =
          (|θ - 1| * |θ - 2|) *
            (|fderiv ℝ (mongeAmpereDet u) x (EuclideanSpace.single i 1)| *
              |fderiv ℝ (mongeAmpereDet u) x (EuclideanSpace.single j 1)|) *
            (mongeAmpereDet u x) ^ (θ - 3) := by ring
      rw [hc]
      have hprod := mul_le_mul ha hb (by positivity) (by norm_num)
      have := mul_le_mul_of_nonneg_right hprod hpow_pos.le
      linarith
    have h2 : |(θ - 1) * ((mongeAmpereDet u x) ^ (θ - 3) * mongeAmpereDet u x) *
        fderiv ℝ (fderiv ℝ (mongeAmpereDet u)) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤
        ((n.factorial : ℝ) * (n : ℝ) * M ^ n) ^ 2 * (mongeAmpereDet u x) ^ (θ - 3) := by
      simp only [abs_mul, abs_of_pos hpow_pos, abs_of_pos hdet_pos]
      have hd : mongeAmpereDet u x *
          |fderiv ℝ (fderiv ℝ (mongeAmpereDet u)) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤
          ((n.factorial : ℝ) * (n : ℝ) * M ^ n) ^ 2 := by
        have hmul := mul_le_mul hD0' hDij (abs_nonneg _) (by positivity)
        have heq : (n.factorial : ℝ) * M ^ n * ((n.factorial : ℝ) * (n : ℝ) ^ 2 * M ^ n) =
            ((n.factorial : ℝ) * (n : ℝ) * M ^ n) ^ 2 := by ring
        linarith
      have hmul2 := mul_le_mul hθ_1 hd (by positivity) zero_le_one
      have hmul3 := mul_le_mul_of_nonneg_right hmul2 hpow_pos.le
      have heq2 : |θ - 1| * ((mongeAmpereDet u x) ^ (θ - 3) * mongeAmpereDet u x) *
          |fderiv ℝ (fderiv ℝ (mongeAmpereDet u)) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| =
          |θ - 1| * (mongeAmpereDet u x *
            |fderiv ℝ (fderiv ℝ (mongeAmpereDet u)) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)|) *
            (mongeAmpereDet u x) ^ (θ - 3) := by ring
      linarith
    exact (abs_add_le _ _).trans (by linarith)
  rw [nonDivergenceOp_apply]
  simp only [Pi.zero_apply, map_zero, zero_mul, add_zero]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hMpow : M ^ (n - 1) * (M ^ n) ^ 2 = M ^ (3 * n - 1) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  calc |∑ i : Fin n, ∑ j : Fin n, mongeAmpereCofactor u x i j *
          fderiv ℝ (fderiv ℝ (fun y ↦ (mongeAmpereDet u y) ^ (θ - 1))) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)|
      ≤ ∑ i : Fin n, ∑ j : Fin n, |mongeAmpereCofactor u x i j| *
          |fderiv ℝ (fderiv ℝ (fun y ↦ (mongeAmpereDet u y) ^ (θ - 1))) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [abs_mul]
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n,
          ((n.factorial : ℝ) * M ^ (n - 1)) *
            (3 * ((n.factorial : ℝ) * (n : ℝ) * M ^ n) ^ 2 * (mongeAmpereDet u x) ^ (θ - 3)) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          mul_le_mul (abs_mongeAmpereCofactor_entry_le hH_entry i j) (hterm_bound i j)
            (abs_nonneg _) (by positivity)
    _ = (3 * (n : ℝ) ^ 4 * (n.factorial : ℝ) ^ 3 * (M ^ (n - 1) * (M ^ n) ^ 2)) *
          (mongeAmpereDet u x) ^ (θ - 3) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ = (3 * (n : ℝ) ^ 4 * (n.factorial : ℝ) ^ 3 * M ^ (3 * n - 1)) *
          (mongeAmpereDet u x) ^ (θ - 3) := by rw [hMpow]

/-- Uniform fourth-order chain-rule bound with constant `C > 0` depending only on `n ≥ 1` and `M`:
for every `u` that is `C⁴` at `x` with positive-definite Hessian, `‖iteratedFDeriv ℝ m u x‖ ≤ M`
(`m ≤ 4`), and `0 ≤ θ ≤ 1`,
`|ℒ_{cof(D²u), 0, 0} ((det D²u) ^ (θ - 1))(x)| ≤ C * (det D²u(x)) ^ (θ - 3)`. -/
theorem exists_abs_nonDivergenceOp_cofactor_det_rpow_le (n : ℕ) (hn : 1 ≤ n) (M : ℝ) :
    ∃ C > 0, ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) (θ : ℝ),
      ContDiffAt ℝ 4 u x →
      (mongeAmpereHessian u x).PosDef →
      (∀ m ≤ 4, ‖iteratedFDeriv ℝ m u x‖ ≤ M) →
      0 ≤ θ → θ ≤ 1 →
      |nonDivergenceOp (mongeAmpereCofactor u) 0 0
          (fun y ↦ (mongeAmpereDet u y) ^ (θ - 1)) x| ≤
        C * (mongeAmpereDet u x) ^ (θ - 3) := by
  let M' : ℝ := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hn)
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  refine ⟨3 * (n : ℝ) ^ 4 * (n.factorial : ℝ) ^ 3 * M' ^ (3 * n - 1), by positivity, ?_⟩
  intro u x θ hu hH hM hθ0 hθ1
  exact abs_nonDivergenceOp_cofactor_det_rpow_le hu hH
    (fun m hm ↦ (hM m hm).trans (le_max_left M 1)) hθ0 hθ1

/-- Uniform fourth-order barrier bound against `d ^ (-3)`: for `n ≥ 1` and `M : ℝ`, there exists
`C > 0` (depending only on `n` and `M`) such that whenever `u` is `C⁴` at `x` with positive-definite
Hessian, `0 < d ≤ mongeAmpereDet u x`, `d ≤ 1`, `‖iteratedFDeriv ℝ m u x‖ ≤ M` (`m ≤ 4`), and
`0 ≤ θ ≤ 1`, we have
`|ℒ_{cof(D²u), 0, 0} ((det D²u) ^ (θ - 1))(x)| ≤ C * d ^ (-3)`. -/
theorem exists_abs_nonDivergenceOp_cofactor_det_rpow_le_rpow_neg_three
    (n : ℕ) (hn : 1 ≤ n) (M : ℝ) :
    ∃ C > 0, ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) (d θ : ℝ),
      ContDiffAt ℝ 4 u x →
      (mongeAmpereHessian u x).PosDef →
      0 < d → d ≤ mongeAmpereDet u x → d ≤ 1 →
      (∀ m ≤ 4, ‖iteratedFDeriv ℝ m u x‖ ≤ M) →
      0 ≤ θ → θ ≤ 1 →
      |nonDivergenceOp (mongeAmpereCofactor u) 0 0
          (fun y ↦ (mongeAmpereDet u y) ^ (θ - 1)) x| ≤
        C * d ^ (-3 : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_nonDivergenceOp_cofactor_det_rpow_le n hn M
  refine ⟨C, hC, fun u x d θ hu hH hd hd_le hd1 hM hθ0 hθ1 ↦ ?_⟩
  have h1 := hbound u x θ hu hH hM hθ0 hθ1
  have h2 : (mongeAmpereDet u x) ^ (θ - 3) ≤ d ^ (-3 : ℝ) :=
    (Real.rpow_le_rpow_of_nonpos hd hd_le (by linarith)).trans
      (Real.rpow_le_rpow_of_exponent_ge hd hd1 (by linarith))
  exact h1.trans (mul_le_mul_of_nonneg_left h2 hC.le)

end FourthOrderBarrier

/-! ### Section 4: Semiconvexity and strong convexity Taylor & midpoint inequalities -/

section SemiconvexTaylor

/-- Second-order characterization of `StrongConvexOn D c f` in 1D for arbitrary `c : ℝ` (covering
both strong convexity `c > 0` and semiconvexity `c < 0`). -/
theorem strongConvexOn_of_deriv2_ge {D : Set ℝ} (hD : Convex ℝ D) {f : ℝ → ℝ} {c : ℝ}
    (hf : ContinuousOn f D) (hf' : DifferentiableOn ℝ f (interior D))
    (hf'' : DifferentiableOn ℝ (deriv f) (interior D))
    (hcurv : ∀ x ∈ interior D, c ≤ deriv (deriv f) x) :
    StrongConvexOn D c f := by
  rw [strongConvexOn_iff_convex]
  have hfun : (fun x : ℝ ↦ f x - c / 2 * ‖x‖ ^ 2) = fun x : ℝ ↦ f x - c / 2 * x ^ 2 := by
    funext x; simp [Real.norm_eq_abs]
  rw [hfun]
  have hq : ContinuousOn (fun x : ℝ ↦ c / 2 * x ^ 2) D := by fun_prop
  have hsub_d1 : ∀ x ∈ interior D,
      HasDerivAt (fun t : ℝ ↦ f t - c / 2 * t ^ 2) (deriv f x - c * x) x := fun x hx ↦ by
    have hdf : HasDerivAt f (deriv f x) x :=
      (hf'.differentiableAt (isOpen_interior.mem_nhds hx)).hasDerivAt
    have hdq : HasDerivAt (fun t : ℝ ↦ c / 2 * t ^ 2) (c * x) x := by
      have h := (hasDerivAt_pow 2 x).const_mul (c / 2)
      convert h using 1; ring
    exact hdf.sub hdq
  have hderiv_eq : ∀ x ∈ interior D,
      deriv (fun t : ℝ ↦ f t - c / 2 * t ^ 2) x = deriv f x - c * x :=
    fun x hx ↦ (hsub_d1 x hx).deriv
  have hsub_d2 : ∀ x ∈ interior D,
      HasDerivAt (deriv (fun t : ℝ ↦ f t - c / 2 * t ^ 2)) (deriv (deriv f) x - c) x := by
    intro x hx
    have hev : deriv (fun t : ℝ ↦ f t - c / 2 * t ^ 2) =ᶠ[𝓝 x] fun t ↦ deriv f t - c * t := by
      filter_upwards [isOpen_interior.mem_nhds hx] with t ht
      exact hderiv_eq t ht
    have hd2 : HasDerivAt (fun t ↦ deriv f t - c * t) (deriv (deriv f) x - c) x := by
      have h1 := (hf''.differentiableAt (isOpen_interior.mem_nhds hx)).hasDerivAt
      have h2 : HasDerivAt (fun t : ℝ ↦ c * t) c x := by simpa using (hasDerivAt_id x).const_mul c
      exact h1.sub h2
    exact hd2.congr_of_eventuallyEq hev
  refine convexOn_of_deriv2_nonneg hD (hf.sub hq)
    (fun x hx ↦ (hsub_d1 x hx).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ (hsub_d2 x hx).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  simp only [Function.iterate_succ, Function.iterate_zero, id_eq, Function.comp_apply]
  rw [(hsub_d2 x hx).deriv]
  linarith [hcurv x hx]

/-- Midpoint inequality for any `c`-strongly convex (or semiconvex when `c < 0`) function on a real
normed space: `2 * f ((1/2) • (p + q)) + (c / 4) * ‖p - q‖ ^ 2 ≤ f p + f q`. -/
theorem midpoint_le_of_strongConvexOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {f : E → ℝ} {c : ℝ} (hf : StrongConvexOn s c f) {p q : E}
    (hp : p ∈ s) (hq : q ∈ s) :
    2 * f ((1 / 2 : ℝ) • (p + q)) + (c / 4) * ‖p - q‖ ^ 2 ≤ f p + f q := by
  have h := hf.2 hp hq (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (by norm_num)
  rw [← smul_add] at h
  simp only [smul_eq_mul] at h
  linarith

/-- First-order Taylor lower bound in 1D for arbitrary `c : ℝ` (strong convexity or semiconvexity):
`deriv f p * (q - p) + (c / 2) * (q - p) ^ 2 ≤ f q - f p`. -/
theorem sub_ge_deriv_mul_add_of_deriv2_ge {D : Set ℝ} (hD : Convex ℝ D) {f : ℝ → ℝ} {c : ℝ}
    (hf : ContinuousOn f D) (hf' : DifferentiableOn ℝ f (interior D))
    (hf'' : DifferentiableOn ℝ (deriv f) (interior D))
    (hcurv : ∀ x ∈ interior D, c ≤ deriv (deriv f) x) {p q : ℝ} (hp : p ∈ D) (hq : q ∈ D)
    (hdp : DifferentiableAt ℝ f p) :
    deriv f p * (q - p) + (c / 2) * (q - p) ^ 2 ≤ f q - f p := by
  have hsc := strongConvexOn_of_deriv2_ge hD hf hf' hf'' hcurv
  have hle := hsc.add_add_le_of_hasFDerivWithinAt hp hq hdp.hasFDerivAt.hasFDerivWithinAt
  have hfd : fderiv ℝ f p (q - p) = deriv f p * (q - p) := by
    have h1 := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L (q - p)) hdp.hasDerivAt.hasFDerivAt.fderiv
    simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm] at h1
    exact h1
  rw [hfd, Real.norm_eq_abs, sq_abs] at hle
  linarith

/-- Midpoint inequality in 1D for arbitrary `c : ℝ`:
`2 * f ((p + q) / 2) + (c / 4) * (p - q) ^ 2 ≤ f p + f q`. -/
theorem midpoint_le_of_deriv2_ge {D : Set ℝ} (hD : Convex ℝ D) {f : ℝ → ℝ} {c : ℝ}
    (hf : ContinuousOn f D) (hf' : DifferentiableOn ℝ f (interior D))
    (hf'' : DifferentiableOn ℝ (deriv f) (interior D))
    (hcurv : ∀ x ∈ interior D, c ≤ deriv (deriv f) x) {p q : ℝ} (hp : p ∈ D) (hq : q ∈ D) :
    2 * f ((p + q) / 2) + (c / 4) * (p - q) ^ 2 ≤ f p + f q := by
  have h := midpoint_le_of_strongConvexOn (strongConvexOn_of_deriv2_ge hD hf hf' hf'' hcurv) hp hq
  simpa [smul_eq_mul, Real.norm_eq_abs, sq_abs, div_eq_inv_mul] using h

/-- Second-order characterization of `StrongConvexOn s c f` on any real inner product space `E` for
arbitrary `c : ℝ` (covering both strong convexity `c > 0` and semiconvexity `c < 0`). -/
theorem strongConvexOn_of_fderiv2_ge {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s : Set E} (hs : Convex ℝ s) {f : E → ℝ} {c : ℝ}
    (hf : ∀ x ∈ s, ContDiffAt ℝ 2 f x)
    (hcurv : ∀ x ∈ s, ∀ v : E, c * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ f) x v v) :
    StrongConvexOn s c f := by
  refine ⟨hs, fun p hp q hq a b ha hb hab ↦ ?_⟩
  let γ : ℝ → E := fun t ↦ p + t • (q - p)
  let φ : ℝ → ℝ := fun t ↦ f (γ t)
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ s := fun t ht ↦ by
    have hcomb : γ t = (1 - t) • p + t • q := by
      simp only [γ, sub_smul, one_smul, smul_sub]; abel
    rw [hcomb]
    exact hs hp hq (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (q - p) t := fun t ↦ by
    have h := ((hasDerivAt_id t).smul_const (q - p)).const_add p
    rwa [one_smul] at h
  have hφ_d1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (fderiv ℝ f (γ t) (q - p)) t := fun t ht ↦
    ((hf (γ t) (hγ_mem t ht)).differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt t
      (hγ_deriv t)
  have hφ_d2 : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (deriv φ) (fderiv ℝ (fderiv ℝ f) (γ t) (q - p) (q - p)) t := fun t ht ↦ by
    have hev : deriv φ =ᶠ[𝓝 t] fun u ↦ fderiv ℝ f (γ u) (q - p) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
      exact (hφ_d1 u (Ioo_subset_Icc_self hu)).deriv
    have hfd2 : DifferentiableAt ℝ (fderiv ℝ f) (γ t) :=
      ((hf (γ t) (hγ_mem t (Ioo_subset_Icc_self ht))).fderiv_right (m := 1)
        (by norm_num)).differentiableAt one_ne_zero
    have hcomp : HasDerivAt (fun u ↦ fderiv ℝ f (γ u) (q - p))
        (fderiv ℝ (fderiv ℝ f) (γ t) (q - p) (q - p)) t := by
      have h1 := ((ContinuousLinearMap.apply ℝ ℝ (q - p)).hasFDerivAt.comp (γ t)
        hfd2.hasFDerivAt).comp_hasDerivAt t (hγ_deriv t)
      exact h1
    exact hcomp.congr_of_eventuallyEq hev
  have hsc : StrongConvexOn (Icc (0 : ℝ) 1) (c * ‖q - p‖ ^ 2) φ := by
    refine strongConvexOn_of_deriv2_ge (convex_Icc 0 1)
      (fun t ht ↦ (hφ_d1 t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hφ_d1 t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦
        (hφ_d2 t (by simpa [interior_Icc] using ht)).differentiableAt.differentiableWithinAt)
      ?_
    intro t ht
    rw [interior_Icc] at ht
    rw [(hφ_d2 t ht).deriv]
    exact hcurv (γ t) (hγ_mem t (Ioo_subset_Icc_self ht)) (q - p)
  have h1 := hsc.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) ha hb hab
  have hγb : γ b = a • p + b • q := by
    have ha' : a = 1 - b := by linarith
    rw [ha']
    simp only [γ, sub_smul, one_smul, smul_sub]; abel
  have hφb : φ (a • (0 : ℝ) + b • (1 : ℝ)) = f (a • p + b • q) := by
    simp [φ, hγb]
  have hφ0 : φ 0 = f p := by simp [φ, γ]
  have hφ1 : φ 1 = f q := by simp [φ, γ]
  rw [hφb, hφ0, hφ1, norm_sub_rev q p] at h1
  simp only [Real.norm_eq_abs, smul_eq_mul, zero_sub, abs_neg, abs_one, one_pow, mul_one] at h1 ⊢
  linarith

/-- Second-order characterization of `StrongConvexOn s c f` on any real Hilbert space `E` using the
gradient Hessian bilinear form `⟪fderiv ℝ (∇ f) x v, v⟫_ℝ`. -/
theorem strongConvexOn_of_inner_fderiv_gradient_ge
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {s : Set E} (hs : Convex ℝ s) {f : E → ℝ} {c : ℝ}
    (hf : ∀ x ∈ s, ContDiffAt ℝ 2 f x)
    (hcurv : ∀ x ∈ s, ∀ v : E, c * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ f) x v, v⟫_ℝ) :
    StrongConvexOn s c f := by
  refine strongConvexOn_of_fderiv2_ge hs hf fun x hx v ↦ ?_
  have h := hcurv x hx v
  rwa [TauCeti.fderiv_gradient, TauCeti.inner_hessianOperator_left] at h

/-- First-order Taylor lower bound on any real Hilbert space `E` for arbitrary `c : ℝ` (covering
both strong convexity `c > 0` and semiconvexity `c < 0`):
`⟪∇ f p, q - p⟫_ℝ + (c / 2) * ‖q - p‖ ^ 2 ≤ f q - f p`. -/
theorem sub_ge_inner_gradient_add_of_fderiv2_ge
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {s : Set E} (hs : Convex ℝ s) {f : E → ℝ} {c : ℝ}
    (hf : ∀ x ∈ s, ContDiffAt ℝ 2 f x)
    (hcurv : ∀ x ∈ s, ∀ v : E, c * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ f) x v v)
    {p q : E} (hp : p ∈ s) (hq : q ∈ s) :
    ⟪∇ f p, q - p⟫_ℝ + (c / 2) * ‖q - p‖ ^ 2 ≤ f q - f p := by
  have hsc := strongConvexOn_of_fderiv2_ge hs hf hcurv
  have hdp : DifferentiableAt ℝ f p := (hf p hp).differentiableAt two_ne_zero
  have hle := hsc.add_add_le_of_hasFDerivWithinAt hp hq hdp.hasFDerivAt.hasFDerivWithinAt
  have hgrad : fderiv ℝ f p (q - p) = ⟪∇ f p, q - p⟫_ℝ := by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  rw [hgrad] at hle
  linarith

/-- First-order Taylor lower bound on any real Hilbert space `E` from the gradient Hessian lower
bound `c * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ f) x v, v⟫_ℝ` for arbitrary `c : ℝ`. -/
theorem sub_ge_inner_gradient_add_of_inner_fderiv_gradient_ge
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {s : Set E} (hs : Convex ℝ s) {f : E → ℝ} {c : ℝ}
    (hf : ∀ x ∈ s, ContDiffAt ℝ 2 f x)
    (hcurv : ∀ x ∈ s, ∀ v : E, c * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ f) x v, v⟫_ℝ)
    {p q : E} (hp : p ∈ s) (hq : q ∈ s) :
    ⟪∇ f p, q - p⟫_ℝ + (c / 2) * ‖q - p‖ ^ 2 ≤ f q - f p :=
  sub_ge_inner_gradient_add_of_fderiv2_ge hs hf
    (fun x hx v ↦ by
      have h := hcurv x hx v
      rwa [TauCeti.fderiv_gradient, TauCeti.inner_hessianOperator_left] at h)
    hp hq

/-- Midpoint inequality on any real inner product space `E` for `C²` functions with Hessian bounded
below by `c : ℝ`:
`2 * f ((1 / 2 : ℝ) • (p + q)) + (c / 4) * ‖p - q‖ ^ 2 ≤ f p + f q`. -/
theorem midpoint_le_of_fderiv2_ge {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s : Set E} (hs : Convex ℝ s) {f : E → ℝ} {c : ℝ}
    (hf : ∀ x ∈ s, ContDiffAt ℝ 2 f x)
    (hcurv : ∀ x ∈ s, ∀ v : E, c * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ f) x v v)
    {p q : E} (hp : p ∈ s) (hq : q ∈ s) :
    2 * f ((1 / 2 : ℝ) • (p + q)) + (c / 4) * ‖p - q‖ ^ 2 ≤ f p + f q :=
  midpoint_le_of_strongConvexOn (strongConvexOn_of_fderiv2_ge hs hf hcurv) hp hq

/-- Midpoint inequality on any real Hilbert space `E` from the gradient Hessian lower bound
`c * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ f) x v, v⟫_ℝ` for arbitrary `c : ℝ`. -/
theorem midpoint_le_of_inner_fderiv_gradient_ge
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {s : Set E} (hs : Convex ℝ s) {f : E → ℝ} {c : ℝ}
    (hf : ∀ x ∈ s, ContDiffAt ℝ 2 f x)
    (hcurv : ∀ x ∈ s, ∀ v : E, c * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ f) x v, v⟫_ℝ)
    {p q : E} (hp : p ∈ s) (hq : q ∈ s) :
    2 * f ((1 / 2 : ℝ) • (p + q)) + (c / 4) * ‖p - q‖ ^ 2 ≤ f p + f q :=
  midpoint_le_of_strongConvexOn (strongConvexOn_of_inner_fderiv_gradient_ge hs hf hcurv) hp hq

end SemiconvexTaylor

/-! ### Section 5: Concrete positive and sharpness witnesses -/

section Witnesses

/-- Positive witness for the SPD matrix Abreu concavity and symmetric trace inequalities on
`2 × 2` positive-definite matrices (`A = 1`, `B = diag(1, 4)`, `θ = 0`). -/
theorem abreuGenerator_matrix_positive_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ,
      A.PosDef ∧ B.PosDef ∧
      abreuGenerator 0 B.det - abreuGenerator 0 A.det <
        A.det ^ ((0 : ℝ) - 1) * (A.adjugate * (B - A)).trace ∧
      A.det ^ ((0 : ℝ) - 1) * (A.adjugate * (A - B)).trace +
        B.det ^ ((0 : ℝ) - 1) * (B.adjugate * (B - A)).trace < 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
  have hA : A.PosDef := Matrix.PosDef.one
  have hB : B.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hdetB : B.det = 4 := by
    simp [B, Matrix.det_diagonal, Fin.prod_univ_two]
  have hadjB : B.adjugate = Matrix.diagonal ![4, 1] := by
    rw [Matrix.adjugate_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B]
  have htrAB : (A.adjugate * (B - A)).trace = 3 := by
    simp [A, B, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]; norm_num
  have htrBA : (B.adjugate * (B - A)).trace = 3 := by
    rw [hadjB]
    simp [A, B, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have htrA_BA : (A.adjugate * (A - B)).trace = -3 := by
    simp [A, B, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]; norm_num
  refine ⟨A, B, hA, hB, ?_, ?_⟩
  · rw [abreuGenerator_zero, abreuGenerator_zero, hdetB, Matrix.det_one, Real.log_one, sub_zero,
      Real.one_rpow, one_mul, htrAB]
    have hlog4 : Real.log 4 < 3 := by
      have hle : Real.log 4 ≤ 3 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
        linarith
      have hne : Real.log 4 ≠ 3 := by
        intro heq
        have h4 : (4 : ℝ) = Real.exp 3 := by rw [← heq, Real.exp_log (by norm_num)]
        have hexp : (2 : ℝ) ^ 3 ≤ Real.exp 3 := by
          have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          calc (2 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
            _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
        linarith
      exact lt_of_le_of_ne hle hne
    exact hlog4
  · rw [Matrix.det_one, Real.one_rpow, one_mul, htrA_BA, hdetB, zero_sub, Real.rpow_neg_one, htrBA]
    norm_num

/-- Sharpness witness: the upper threshold `θ ≤ 1 / n` in `concaveOn_abreuGeneratorScaled` is
necessary; for `n = 2` and `θ = 1 > 1 / 2`, `abreuGeneratorScaled 2 1` is not concave on
`(0, ∞)`. -/
theorem not_concaveOn_abreuGeneratorScaled_sharpness :
    ¬ ConcaveOn ℝ (Ioi (0 : ℝ)) (abreuGeneratorScaled 2 1) := by
  intro hconc
  have h := hconc.2 (show (1 : ℝ) ∈ Ioi (0 : ℝ) by norm_num)
    (show (3 : ℝ) ∈ Ioi (0 : ℝ) by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [abreuGeneratorScaled_apply, abreuGenerator_of_ne_zero one_ne_zero, Real.rpow_one,
    div_one, smul_eq_mul] at h
  norm_num at h

/-- Sharpness witness: `abreuGenerator_det_sub_le` fails for `n = 2` and `θ = 1 > 1 / 2` on
positive-definite matrices `A = 1`, `B = 2 • 1`. -/
theorem abreuGenerator_det_sub_sharpness_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ,
      A.PosDef ∧ B.PosDef ∧
      A.det ^ ((1 : ℝ) - 1) * (A.adjugate * (B - A)).trace <
        abreuGenerator 1 B.det - abreuGenerator 1 A.det := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let B : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
  have hA : A.PosDef := Matrix.PosDef.one
  have hB : B.PosDef := Matrix.PosDef.one.smul (by norm_num)
  refine ⟨A, B, hA, hB, ?_⟩
  have hdetB : B.det = 4 := by
    simp [B, Fintype.card_fin]; norm_num
  have htr : (A.adjugate * (B - A)).trace = 2 := by
    simp [A, B, Matrix.trace, Matrix.diag_apply]; norm_num
  rw [Matrix.det_one, sub_self, Real.rpow_zero, one_mul, htr, hdetB,
    abreuGenerator_of_ne_zero one_ne_zero, abreuGenerator_one]
  norm_num

/-- Active witness for the fourth-order barrier operator bound on `EuclideanSpace ℝ (Fin 2)` using
the smooth strictly convex quadratic bowl `mongeAmpereBowl 2 0 1`. -/
theorem nonDivergenceOp_cofactor_det_rpow_bowl_witness (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ContDiffAt ℝ 4 (mongeAmpereBowl 2 (0 : EuclideanSpace ℝ (Fin 2)) 1) x ∧
    (mongeAmpereHessian (mongeAmpereBowl 2 (0 : EuclideanSpace ℝ (Fin 2)) 1) x).PosDef ∧
    mongeAmpereDet (mongeAmpereBowl 2 (0 : EuclideanSpace ℝ (Fin 2)) 1) x = 4 ∧
    nonDivergenceOp
      (mongeAmpereCofactor (mongeAmpereBowl 2 (0 : EuclideanSpace ℝ (Fin 2)) 1)) 0 0
      (fun y ↦
        (mongeAmpereDet (mongeAmpereBowl 2 (0 : EuclideanSpace ℝ (Fin 2)) 1) y) ^ (θ - 1)) x =
      0 := by
  have hcd : ContDiffAt ℝ 4 (mongeAmpereBowl 2 (0 : EuclideanSpace ℝ (Fin 2)) 1) x := by
    have hfun : mongeAmpereBowl 2 (0 : EuclideanSpace ℝ (Fin 2)) 1 =
        fun y ↦ (2 / 2 : ℝ) * ‖y - 0‖ ^ 2 - (2 / 2 : ℝ) * (1 : ℝ) ^ 2 := by
      funext y
      simp [mongeAmpereBowl_apply]
    rw [hfun]
    have hsq : ContDiff ℝ 4 (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) := by
      have : (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) = fun y ↦ ⟪y, y⟫_ℝ := by
        funext y; exact (real_inner_self_eq_norm_sq y).symm
      rw [this]
      exact contDiff_id.inner ℝ contDiff_id
    exact ((contDiff_const.mul (hsq.comp (contDiff_id.sub contDiff_const))).sub
      contDiff_const).contDiffAt
  have hpos :
      (mongeAmpereHessian (mongeAmpereBowl 2 (0 : EuclideanSpace ℝ (Fin 2)) 1) x).PosDef := by
    rw [mongeAmpereHessian_mongeAmpereBowl]
    exact Matrix.PosDef.one.smul (by norm_num)
  have hdet : mongeAmpereDet (mongeAmpereBowl 2 (0 : EuclideanSpace ℝ (Fin 2)) 1) x = 4 := by
    rw [mongeAmpereDet_mongeAmpereBowl]; norm_num
  have hconst : (fun y ↦ (mongeAmpereDet (mongeAmpereBowl 2 (0 : EuclideanSpace ℝ (Fin 2)) 1) y) ^
      (θ - 1)) = fun _ ↦ (4 : ℝ) ^ (θ - 1) := by
    funext y
    rw [mongeAmpereDet_mongeAmpereBowl]; norm_num
  refine ⟨hcd, hpos, hdet, ?_⟩
  rw [hconst, nonDivergenceOp_const]
  simp

/-- Positive strong-convexity (`c = 2 > 0`) and semiconvexity (`c = -2 < 0`, non-convex) quadratic
witnesses on `EuclideanSpace ℝ (Fin 2)`. -/
theorem strongConvex_and_semiconvex_quadratic_witness :
    StrongConvexOn (univ : Set (EuclideanSpace ℝ (Fin 2))) 2 (fun x ↦ ‖x‖ ^ 2) ∧
    StrongConvexOn (univ : Set (EuclideanSpace ℝ (Fin 2))) (-2) (fun x ↦ -‖x‖ ^ 2) ∧
    ¬ ConvexOn ℝ (univ : Set (EuclideanSpace ℝ (Fin 2))) (fun x ↦ -‖x‖ ^ 2) := by
  have hpos : StrongConvexOn (univ : Set (EuclideanSpace ℝ (Fin 2))) 2 (fun x ↦ ‖x‖ ^ 2) := by
    rw [strongConvexOn_iff_convex]
    have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 - (2 : ℝ) / 2 * ‖x‖ ^ 2) =
        fun _ ↦ (0 : ℝ) := by funext x; ring
    rw [hfun]
    exact convexOn_const 0 convex_univ
  have hsemi : StrongConvexOn (univ : Set (EuclideanSpace ℝ (Fin 2))) (-2) (fun x ↦ -‖x‖ ^ 2) := by
    rw [strongConvexOn_iff_convex]
    have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦ -‖x‖ ^ 2 - (-2 : ℝ) / 2 * ‖x‖ ^ 2) =
        fun _ ↦ (0 : ℝ) := by funext x; ring
    rw [hfun]
    exact convexOn_const 0 convex_univ
  have hnot : ¬ ConvexOn ℝ (univ : Set (EuclideanSpace ℝ (Fin 2))) (fun x ↦ -‖x‖ ^ 2) := by
    intro hc
    let e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have he : ‖e‖ = 1 := by simp [e]
    have h := hc.2 (mem_univ e) (mem_univ (-e))
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    have hzero : (1 / 2 : ℝ) • e + (1 / 2 : ℝ) • (-e) = 0 := by
      rw [smul_neg, add_neg_cancel]
    dsimp only at h
    rw [hzero, norm_zero, norm_neg, he] at h
    norm_num at h
  exact ⟨hpos, hsemi, hnot⟩

end Witnesses

end TauCeti.PDE
