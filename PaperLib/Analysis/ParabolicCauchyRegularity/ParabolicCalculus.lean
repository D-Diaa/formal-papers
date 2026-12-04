module

public import PaperLib.Analysis.ParabolicCauchyRegularity.LinearParabolicSolver

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.PDE.Parabolic.Holder.Backward
import TauCeti.Analysis.PDE.Parabolic.Holder.Trace

/-!
# Calculus, Gronwall, and Smooth `L¹₁` Duality Helpers

Coordinate partial derivatives, Schwarz symmetry, whole-space integration by parts, algebraic
Cauchy–Schwarz/Young absorption, differential Gronwall inequalities, Japanese-bracket
integrability, and smooth `L¹₁` duality pairing on `ℝ^d`.

## Main declarations

* `TauCeti.PDE.partialDeriv`, `TauCeti.PDE.partialDeriv_apply`, `TauCeti.PDE.partialDeriv_add`,
  `TauCeti.PDE.partialDeriv_sub`, `TauCeti.PDE.partialDeriv_mul`, `TauCeti.PDE.partialDeriv_sum`,
  `TauCeti.PDE.partialDeriv_eq_fderiv_fderiv`, `TauCeti.PDE.partialDeriv_comm`,
  `TauCeti.PDE.sum_partialDeriv_sq_eq_norm_gradient_sq`: coordinate partial derivatives on `ℝ^d`,
  linearity and product rules, Schwarz symmetry, and Euclidean gradient norm identity.
* `TauCeti.PDE.integral_mul_partialDeriv_eq_neg`, `TauCeti.PDE.mollifyDiffusion_sum_partial_ge`,
  `TauCeti.PDE.two_mul_abs_sum_mul_le`, `TauCeti.PDE.gronwall_energy_le_of_hasDerivAt`:
  whole-space integration by parts, coordinate coercivity of mollified diffusions, bilinear
  Cauchy–Schwarz/Young absorption, and differential Gronwall inequality with dissipation.
* `TauCeti.PDE.integrable_of_abs_le_japaneseBracket_neg`,
  `TauCeti.PDE.exists_smooth_compactSupport_pairing_ge`,
  `TauCeti.PDE.integral_japaneseBracket_abs_le_of_pairing`: Japanese-bracket integrability
  criterion and smooth compactly supported `L¹₁` duality pairing.
-/

public section
noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Metric Set Topology
open TauCeti TauCeti.ParabolicSpaceTime TauCeti.ParabolicC2HolderSpace
open PaperLib.Analysis.SpecialFunctions PaperLib.PDE
open scoped BoundedContinuousFunction ContDiff Convolution ENNReal InnerProductSpace NNReal

/-! ### 1. Coordinate partial derivatives, Schwarz symmetry, and algebraic helpers -/

section PartialDerivHelpers

/-- Coordinate partial derivative `∂_{e_k} f(x) = D f(x)(e_k)` on `ℝ^d`. -/
def partialDeriv {d : ℕ} (k : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single k 1)

/-- Pointwise evaluation formula for `partialDeriv`. -/
@[simp]
theorem partialDeriv_apply {d : ℕ} (k : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv k f x = fderiv ℝ f x (EuclideanSpace.single k 1) := by
  simp [partialDeriv]

/-- Additivity of the coordinate partial derivative `partialDeriv k` at a point of
differentiability. -/
theorem partialDeriv_add {d : ℕ} (k : Fin d) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    partialDeriv k (fun w ↦ f w + g w) x = partialDeriv k f x + partialDeriv k g x := by
  simp only [partialDeriv_apply, fderiv_fun_add hf hg, _root_.add_apply]

/-- Linearity of `partialDeriv k` under pointwise subtraction at a point of differentiability. -/
theorem partialDeriv_sub {d : ℕ} (k : Fin d) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    partialDeriv k (fun w ↦ f w - g w) x = partialDeriv k f x - partialDeriv k g x := by
  simp only [partialDeriv_apply, fderiv_fun_sub hf hg, _root_.sub_apply]

/-- Product rule for the coordinate partial derivative `partialDeriv k`. -/
theorem partialDeriv_mul {d : ℕ} (k : Fin d) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    partialDeriv k (fun w ↦ f w * g w) x =
      f x * partialDeriv k g x + partialDeriv k f x * g x := by
  simp only [partialDeriv_apply, fderiv_fun_mul hf hg, _root_.add_apply, _root_.smul_apply,
    smul_eq_mul, mul_comm (g x)]

/-- Coordinate partial derivative of a finite pointwise sum of differentiable functions. -/
theorem partialDeriv_sum {d : ℕ} {ι : Type*} (s : Finset ι) (k : Fin d)
    {f : ι → EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    partialDeriv k (fun w ↦ ∑ i ∈ s, f i w) x = ∑ i ∈ s, partialDeriv k (f i) x := by
  simp only [partialDeriv_apply, fderiv_fun_sum hf, _root_.sum_apply]

/-- Iterated coordinate partial derivatives of a `C²` function agree with the second Fréchet
derivative evaluated on standard basis vectors. -/
theorem partialDeriv_eq_fderiv_fderiv {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f) (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv i (partialDeriv j f) x =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  have hpf : partialDeriv j f = fun w ↦ fderiv ℝ f w (EuclideanSpace.single j 1) :=
    funext fun w ↦ partialDeriv_apply j f w
  have hd : HasFDerivAt (partialDeriv j f)
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).comp
        (fderiv ℝ (fderiv ℝ f) x)) x := by
    rw [hpf]
    simpa [Function.comp_def] using
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).hasFDerivAt.comp x
        ((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt
  simp only [partialDeriv_apply, hd.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply]

/-- Schwarz symmetry `∂_i ∂_j f = ∂_j ∂_i f` for coordinate partial derivatives of a `C²`
function on `ℝ^d`. -/
theorem partialDeriv_comm {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f) (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv i (partialDeriv j f) x = partialDeriv j (partialDeriv i f) x := by
  rw [partialDeriv_eq_fderiv_fderiv hf i j x, partialDeriv_eq_fderiv_fderiv hf j i x]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp))
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- The sum of squares of coordinate partial derivatives equals `‖∇f(x)‖²` at any point of
differentiability. -/
theorem sum_partialDeriv_sq_eq_norm_gradient_sq {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) :
    ∑ k : Fin d, (partialDeriv k f x) ^ 2 = ‖gradient f x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcoord : gradient f x k = partialDeriv k f x := by
    have h1 := congrArg
      (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L (EuclideanSpace.single k 1))
      hf.hasGradientAt.hasFDerivAt.fderiv
    rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_right] at h1
    simpa [partialDeriv_apply] using h1.symm
  rw [hcoord, Real.norm_eq_abs, sq_abs]

/-- Whole-space integration by parts `∫ f · ∂_k g = -∫ ∂_k f · g` for everywhere differentiable
functions with integrable products. -/
theorem integral_mul_partialDeriv_eq_neg {d : ℕ} (k : Fin d)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf'g : Integrable (fun x ↦ partialDeriv k f x * g x) volume)
    (hfg' : Integrable (fun x ↦ f x * partialDeriv k g x) volume)
    (hfg : Integrable (fun x ↦ f x * g x) volume)
    (hf : ∀ x, DifferentiableAt ℝ f x) (hg : ∀ x, DifferentiableAt ℝ g x) :
    ∫ x, f x * partialDeriv k g x = -∫ x, partialDeriv k f x * g x :=
  integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hf'g hfg' hfg
    (fun x _ ↦ hf x) (fun x _ ↦ hg x)

/-- Quadratic coercivity in coordinate partial derivatives for a mollified diffusion `A_ε`. -/
theorem mollifyDiffusion_sum_partial_ge {d m : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam C_A : ℝ} (hB : DiffusionBoundsOn U K A lam Lam C_A)
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {ε : ℝ} (hε : 0 < ε) {t : ℝ} (hyt : y t ∈ K)
    (x : EuclideanSpace ℝ (Fin d)) (ξ : Fin d → ℝ) :
    lam * ∑ i : Fin d, (ξ i) ^ 2 ≤
      ∑ i : Fin d, ∑ j : Fin d,
        mollifyDiffusionEntry (mollifierBump d hε) (A (y t)) i j x * ξ i * ξ j := by
  let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 ξ
  have hell := (hB.mollifyDiffusion_elliptic (mollifierBump d hε) hyt x v).1
  have hnorm : ‖v‖ ^ 2 = ∑ i : Fin d, (ξ i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [v, Real.norm_eq_abs, sq_abs]
  have hinner : inner ℝ v ((mollifyDiffusion (mollifierBump d hε) (A (y t)) x).toEuclideanLin v) =
      ∑ i : Fin d, ∑ j : Fin d,
        mollifyDiffusionEntry (mollifierBump d hε) (A (y t)) i j x * ξ i * ξ j := by
    simp only [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      RCLike.inner_apply, conj_trivial, mollifyDiffusion_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [v]
    ring
  rw [hnorm, hinner] at hell
  exact hell

/-- Elementary bilinear Cauchy–Schwarz + Young absorption on `Fin d`. -/
theorem two_mul_abs_sum_mul_le {d : ℕ} {c : Fin d → Fin d → ℝ} {a b : Fin d → ℝ}
    {M η : ℝ} (hM : 0 ≤ M) (hη : 0 < η) (hc : ∀ i j, |c i j| ≤ M) :
    2 * |∑ i : Fin d, ∑ j : Fin d, c i j * a i * b j| ≤
      η * (∑ i : Fin d, (a i) ^ 2) + ((d : ℝ) ^ 2 * M ^ 2 / η) * (∑ j : Fin d, (b j) ^ 2) := by
  by_cases hd0 : d = 0
  · subst hd0; simp
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
  set SA : ℝ := ∑ i : Fin d, |a i|
  set SB : ℝ := ∑ j : Fin d, |b j|
  have h1 : |∑ i : Fin d, ∑ j : Fin d, c i j * a i * b j| ≤ M * SA * SB := by
    calc |∑ i : Fin d, ∑ j : Fin d, c i j * a i * b j|
        ≤ ∑ i : Fin d, |∑ j : Fin d, c i j * a i * b j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin d, ∑ j : Fin d, |c i j * a i * b j| :=
          Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin d, ∑ j : Fin d, M * |a i| * |b j| := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hc i j) (abs_nonneg _)) (abs_nonneg _)
      _ = M * SA * SB := by
          rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
  have hSA : SA ^ 2 ≤ (d : ℝ) * ∑ i : Fin d, (a i) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Fin d ↦ |a i|)
    simpa [SA, sq_abs] using h
  have hSB : SB ^ 2 ≤ (d : ℝ) * ∑ j : Fin d, (b j) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j : Fin d ↦ |b j|)
    simpa [SB, sq_abs] using h
  have hyoung : 2 * (M * SA * SB) ≤ (η / d) * SA ^ 2 + ((d : ℝ) * M ^ 2 / η) * SB ^ 2 := by
    have hsq : 0 ≤ (Real.sqrt (η / d) * SA - Real.sqrt ((d : ℝ) * M ^ 2 / η) * SB) ^ 2 :=
      sq_nonneg _
    have hprod : Real.sqrt (η / d) * Real.sqrt ((d : ℝ) * M ^ 2 / η) = M := by
      rw [← Real.sqrt_mul (div_nonneg hη.le hd_pos.le)]
      have hcancel : (η / (d : ℝ)) * ((d : ℝ) * M ^ 2 / η) = M ^ 2 := by
        field_simp [hη.ne', hd_pos.ne']
      rw [hcancel, Real.sqrt_sq hM]
    have h1sq : Real.sqrt (η / d) ^ 2 = η / d := Real.sq_sqrt (div_nonneg hη.le hd_pos.le)
    have h2sq : Real.sqrt ((d : ℝ) * M ^ 2 / η) ^ 2 = (d : ℝ) * M ^ 2 / η :=
      Real.sq_sqrt (div_nonneg (mul_nonneg hd_pos.le (sq_nonneg M)) hη.le)
    have hexp : (Real.sqrt (η / d) * SA - Real.sqrt ((d : ℝ) * M ^ 2 / η) * SB) ^ 2 =
        (η / d) * SA ^ 2 + ((d : ℝ) * M ^ 2 / η) * SB ^ 2 - 2 * (M * SA * SB) := by
      calc (Real.sqrt (η / d) * SA - Real.sqrt ((d : ℝ) * M ^ 2 / η) * SB) ^ 2
          = Real.sqrt (η / d) ^ 2 * SA ^ 2 +
              Real.sqrt ((d : ℝ) * M ^ 2 / η) ^ 2 * SB ^ 2 -
              2 * (Real.sqrt (η / d) * Real.sqrt ((d : ℝ) * M ^ 2 / η) * SA * SB) := by ring
        _ = (η / d) * SA ^ 2 + ((d : ℝ) * M ^ 2 / η) * SB ^ 2 - 2 * (M * SA * SB) := by
              rw [h1sq, h2sq, hprod]
    linarith
  have hA : (η / d) * SA ^ 2 ≤ η * ∑ i : Fin d, (a i) ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hSA (div_nonneg hη.le hd_pos.le)
    have hsimp : (η / (d : ℝ)) * ((d : ℝ) * ∑ i : Fin d, (a i) ^ 2) =
        η * ∑ i : Fin d, (a i) ^ 2 := by
      field_simp [hd_pos.ne']
    linarith
  have hB : ((d : ℝ) * M ^ 2 / η) * SB ^ 2 ≤
      ((d : ℝ) ^ 2 * M ^ 2 / η) * ∑ j : Fin d, (b j) ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hSB
      (div_nonneg (mul_nonneg hd_pos.le (sq_nonneg M)) hη.le)
    have hsimp : ((d : ℝ) * M ^ 2 / η) * ((d : ℝ) * ∑ j : Fin d, (b j) ^ 2) =
        ((d : ℝ) ^ 2 * M ^ 2 / η) * ∑ j : Fin d, (b j) ^ 2 := by
      ring
    linarith
  linarith

/-- One-dimensional differential Gronwall inequality with nonnegative dissipation `D` and source
`R` on `[t₀, t₁]`. -/
theorem gronwall_energy_le_of_hasDerivAt {t₀ t₁ C : ℝ} (hC : 0 ≤ C)
    {E E' D R : ℝ → ℝ}
    (hE_cont : ContinuousOn E (Icc t₀ t₁))
    (hE_deriv : ∀ s ∈ Ioo t₀ t₁, HasDerivAt E (E' s) s)
    (hE'_int : IntervalIntegrable E' volume t₀ t₁)
    (hD_int : IntervalIntegrable D volume t₀ t₁)
    (hR_int : IntervalIntegrable R volume t₀ t₁)
    (hD_nonneg : ∀ s ∈ Icc t₀ t₁, 0 ≤ D s)
    (hR_nonneg : ∀ s ∈ Icc t₀ t₁, 0 ≤ R s)
    (hineq : ∀ s ∈ Ioo t₀ t₁, E' s + D s ≤ C * E s + R s)
    {t : ℝ} (ht : t ∈ Icc t₀ t₁) :
    E t + ∫ s in t₀..t, D s ≤ Real.exp (C * (t - t₀)) * (E t₀ + ∫ s in t₀..t, R s) := by
  let w : ℝ → ℝ := fun s ↦ Real.exp (-C * (s - t₀))
  have hw_cont : Continuous w :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))
  have hw_deriv : ∀ s, HasDerivAt w (-C * w s) s := fun s ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ -C * (u - t₀)) (-C) s := by
      simpa using ((hasDerivAt_id s).sub_const t₀).const_mul (-C)
    simpa [w, mul_comm] using h1.exp
  let φ : ℝ → ℝ := fun s ↦ w s * E s
  let φ' : ℝ → ℝ := fun s ↦ w s * (E' s - C * E s)
  have hφ_cont : ContinuousOn φ (Icc t₀ t) :=
    (hw_cont.continuousOn.mul hE_cont).mono (Icc_subset_Icc_right ht.2)
  have hφ_deriv : ∀ s ∈ Ioo t₀ t, HasDerivAt φ (φ' s) s := fun s hs ↦ by
    have hs' : s ∈ Ioo t₀ t₁ := ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩
    refine ((hw_deriv s).mul (hE_deriv s hs')).congr_deriv ?_
    simp only [φ']; ring
  have hφ'_int : IntervalIntegrable φ' volume t₀ t := by
    have hE'_sub : IntervalIntegrable E' volume t₀ t :=
      hE'_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le ht.1 ht.2))
    have hE_int : IntervalIntegrable E volume t₀ t :=
      (hE_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    have h1 : IntervalIntegrable (fun s ↦ E' s - C * E s) volume t₀ t :=
      hE'_sub.sub (hE_int.const_mul C)
    exact h1.continuousOn_mul hw_cont.continuousOn
  have hftc : ∫ s in t₀..t, φ' s = φ t - φ t₀ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hφ_cont hφ_deriv hφ'_int
  have hD_sub : IntervalIntegrable D volume t₀ t :=
    hD_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le ht.1 ht.2))
  have hR_sub : IntervalIntegrable R volume t₀ t :=
    hR_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le ht.1 ht.2))
  have hwD_int : IntervalIntegrable (fun s ↦ w s * D s) volume t₀ t :=
    hD_sub.continuousOn_mul hw_cont.continuousOn
  have hwR_int : IntervalIntegrable (fun s ↦ w s * R s) volume t₀ t :=
    hR_sub.continuousOn_mul hw_cont.continuousOn
  have hcomp : ∫ s in t₀..t, φ' s ≤ ∫ s in t₀..t, (w s * R s - w s * D s) := by
    refine intervalIntegral.integral_mono_ae_restrict ht.1 hφ'_int (hwR_int.sub hwD_int) ?_
    have hne0 : ∀ᵐ s : ℝ ∂volume, s ≠ t₀ := by rw [ae_iff]; simp
    have hne1 : ∀ᵐ s : ℝ ∂volume, s ≠ t := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae hne0, ae_restrict_of_ae hne1] with s hs h0 h1
    have hs_oo : s ∈ Ioo t₀ t₁ :=
      ⟨lt_of_le_of_ne hs.1 (Ne.symm h0), lt_of_lt_of_le (lt_of_le_of_ne hs.2 h1) ht.2⟩
    have hw_pos : 0 ≤ w s := (Real.exp_pos _).le
    have hin := hineq s hs_oo
    dsimp only [φ']
    nlinarith
  rw [hftc, intervalIntegral.integral_sub hwR_int hwD_int] at hcomp
  have hR_le : ∫ s in t₀..t, w s * R s ≤ ∫ s in t₀..t, R s := by
    refine intervalIntegral.integral_mono_on ht.1 hwR_int hR_sub fun s hs ↦ ?_
    have hw1 : w s ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
    exact mul_le_of_le_one_left (hR_nonneg s ⟨hs.1, hs.2.trans ht.2⟩) hw1
  have hD_ge : w t * ∫ s in t₀..t, D s ≤ ∫ s in t₀..t, w s * D s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on ht.1 (hD_sub.const_mul (w t)) hwD_int fun s hs ↦ ?_
    have hwt : w t ≤ w s := Real.exp_le_exp.mpr (by nlinarith [hs.2])
    exact mul_le_mul_of_nonneg_right hwt (hD_nonneg s ⟨hs.1, hs.2.trans ht.2⟩)
  have hφ0 : φ t₀ = E t₀ := by simp [φ, w]
  have hbound : w t * (E t + ∫ s in t₀..t, D s) ≤ E t₀ + ∫ s in t₀..t, R s := by
    dsimp only [φ] at hcomp
    linarith
  have hmul := mul_le_mul_of_nonneg_left hbound (Real.exp_pos (C * (t - t₀))).le
  have hcancel : Real.exp (C * (t - t₀)) * w t = 1 := by
    simp only [w, ← Real.exp_add]
    rw [show C * (t - t₀) + -C * (t - t₀) = 0 by ring, Real.exp_zero]
  rw [← mul_assoc, hcancel, one_mul] at hmul
  exact hmul

end PartialDerivHelpers

/-! ### 2. Japanese-bracket integrability and smooth `L¹₁` duality pairing -/

section IntegrabilityAndDuality

/-- Any measurable function bounded in absolute value by `C ⟨x⟩^{-r}` with `r > d` is integrable
on `ℝ^d`. -/
theorem integrable_of_abs_le_japaneseBracket_neg {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {C r : ℝ} (hr : (d : ℝ) < r)
    (hm : AEStronglyMeasurable f volume)
    (hbd : ∀ x, |f x| ≤ C * japaneseBracket x ^ (-r)) :
    Integrable f volume := by
  refine ((integrable_japaneseBracket_rpow_neg hr).const_mul C).mono' hm
    (Eventually.of_forall fun x ↦ ?_)
  simpa [Real.norm_eq_abs] using hbd x

/-- Smooth compactly supported `L¹₁` duality test function approaching `∫ ⟨x⟩ |f x|` within `δ`. -/
theorem exists_smooth_compactSupport_pairing_ge {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemWeightedL1 1 f)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ (∀ x, |F x| ≤ 1) ∧
      (∫ x, japaneseBracket x * |f x|) - δ ≤ ∫ x, f x * (japaneseBracket x * F x) := by
  have hbr_f : Integrable (fun x ↦ japaneseBracket x * f x) volume := by
    simpa [memWeightedL1_iff, Real.rpow_one] using hf
  have hbr_abs : Integrable (fun x ↦ japaneseBracket x * |f x|) volume := by
    refine hbr_f.norm.congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (japaneseBracket_nonneg x)]
  have hf_meas : AEStronglyMeasurable f volume := by
    have heq : f = fun x ↦ (japaneseBracket x)⁻¹ * (japaneseBracket x * f x) := by
      ext x; rw [inv_mul_cancel_left₀ (japaneseBracket_pos x).ne']
    rw [heq]
    exact (continuous_japaneseBracket.inv₀
      fun x ↦ (japaneseBracket_pos x).ne').aestronglyMeasurable.mul hbr_f.aestronglyMeasurable
  let f₀ : EuclideanSpace ℝ (Fin d) → ℝ := hf_meas.mk f
  have hf_eq : f =ᵐ[volume] f₀ := hf_meas.ae_eq_mk
  have hf₀_meas : Measurable f₀ := hf_meas.stronglyMeasurable_mk.measurable
  let sgn : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ if 0 ≤ f₀ x then 1 else -1
  have hsgn_meas : Measurable sgn :=
    Measurable.ite (measurableSet_le measurable_const hf₀_meas) measurable_const measurable_const
  have hsgn_abs : ∀ x, |sgn x| ≤ 1 := fun x ↦ by
    dsimp only [sgn]; split_ifs <;> norm_num
  have hsgn_mul : ∀ x, f₀ x * sgn x = |f₀ x| := fun x ↦ by
    dsimp only [sgn]
    split_ifs with h
    · rw [mul_one, abs_of_nonneg h]
    · rw [mul_neg_one, abs_of_neg (lt_of_not_ge h)]
  -- Step 1: truncate `sgn` to a closed ball `closedBall 0 N`
  let sN : ℕ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun N ↦ (closedBall (0 : EuclideanSpace ℝ (Fin d)) (N : ℝ)).indicator sgn
  have htend_N : Tendsto (fun N : ℕ ↦ ∫ x, f x * (japaneseBracket x * sN N x)) atTop
      (𝓝 (∫ x, japaneseBracket x * |f x|)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ japaneseBracket x * |f x|)
      (fun N ↦ ?_) hbr_abs (fun N ↦ Eventually.of_forall fun x ↦ ?_) ?_
    · have hsN_m : Measurable (sN N) := hsgn_meas.indicator measurableSet_closedBall
      exact hf_meas.mul (continuous_japaneseBracket.aestronglyMeasurable.mul
        hsN_m.aestronglyMeasurable)
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (japaneseBracket_nonneg x)]
      have h1 : |sN N x| ≤ 1 := by
        dsimp only [sN]
        by_cases hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (N : ℝ)
        · rw [indicator_of_mem hx]; exact hsgn_abs x
        · rw [indicator_of_notMem hx, abs_zero]; exact zero_le_one
      have h2 := mul_le_mul_of_nonneg_left h1
        (mul_nonneg (abs_nonneg (f x)) (japaneseBracket_nonneg x))
      linarith
    · filter_upwards [hf_eq] with x hx
      obtain ⟨N₀, hN₀⟩ := exists_nat_ge ‖x‖
      refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N₀, fun N hN ↦ ?_⟩)
      have hxN : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (N : ℝ) := by
        rw [mem_closedBall, dist_zero_right]
        exact hN₀.trans (Nat.cast_le.mpr hN)
      simp only [sN, indicator_of_mem hxN, hx]
      rw [mul_left_comm, hsgn_mul]
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp htend_N).1
    ((∫ x, japaneseBracket x * |f x|) - δ / 2) (by linarith))
  have hN' : (∫ x, japaneseBracket x * |f x|) - δ / 2 <
      ∫ x, f x * (japaneseBracket x * sN N x) := hN N le_rfl
  -- Step 2: mollify `sN N` by `mollifierBump d (1 / (n + 1))`
  let g : EuclideanSpace ℝ (Fin d) → ℝ := sN N
  have hg_meas : Measurable g := hsgn_meas.indicator measurableSet_closedBall
  have hg_abs : ∀ x, |g x| ≤ 1 := fun x ↦ by
    dsimp only [g, sN]
    by_cases hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (N : ℝ)
    · rw [indicator_of_mem hx]; exact hsgn_abs x
    · rw [indicator_of_notMem hx, abs_zero]; exact zero_le_one
  have hg_supp : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (N : ℝ)) fun x hx ↦ by
      by_contra hmem
      exact hx (indicator_of_notMem hmem _)
  have hg_loc : LocallyIntegrable g volume := by
    have hi : Integrable g volume := by
      refine (integrable_indicator_iff measurableSet_closedBall).mpr ?_
      refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_closedBall_lt_top.ne)).mono'
        hsgn_meas.aestronglyMeasurable.restrict
        (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hsgn_abs x)
    exact hi.locallyIntegrable
  let ρ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := fun n ↦
    { rIn := ((n : ℝ) + 1)⁻¹ / 2
      rOut := ((n : ℝ) + 1)⁻¹
      rIn_pos := by positivity
      rIn_lt_rOut := half_lt_self (inv_pos.mpr (Nat.cast_add_one_pos n)) }
  let F : ℕ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun n ↦ (ρ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g
  have hF_cd : ∀ n, ContDiff ℝ ∞ (F n) := fun n ↦
    ((ρ n).hasCompactSupport_normed (μ := volume)).contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) ((ρ n).contDiff_normed (n := ⊤)) hg_loc
  have hF_supp : ∀ n, HasCompactSupport (F n) := fun n ↦
    ((ρ n).hasCompactSupport_normed (μ := volume)).convolution
      (ContinuousLinearMap.lsmul ℝ ℝ) hg_supp
  have hF_abs : ∀ n x, |F n x| ≤ 1 := fun n x ↦ by
    have h1 := dist_convolution_le (μ := volume) (x₀ := x) (z₀ := (0 : ℝ)) (ε := 1)
      zero_le_one (ρ n).support_normed_eq.subset (ρ n).nonneg_normed (ρ n).integral_normed
      hg_meas.aestronglyMeasurable (fun w _ ↦ by simpa [Real.dist_eq] using hg_abs w)
    simpa [F, Real.dist_eq] using h1
  have hρ_tend : Tendsto (fun n : ℕ ↦ (ρ n).rOut) atTop (𝓝 0) := by
    simpa [ρ] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hρ_ratio : ∀ᶠ n in atTop, (ρ n).rOut ≤ (2 : ℝ) * (ρ n).rIn :=
    Eventually.of_forall fun n ↦ by
      dsimp only [ρ]
      linarith
  have hF_ae : ∀ᵐ x ∂volume, Tendsto (fun n ↦ F n x) atTop (𝓝 (g x)) :=
    ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hρ_tend hρ_ratio hg_loc
  have htend_n : Tendsto (fun n : ℕ ↦ ∫ x, f x * (japaneseBracket x * F n x)) atTop
      (𝓝 (∫ x, f x * (japaneseBracket x * g x))) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ japaneseBracket x * |f x|)
      (fun n ↦ hf_meas.mul (continuous_japaneseBracket.aestronglyMeasurable.mul
        (hF_cd n).continuous.aestronglyMeasurable))
      hbr_abs
      (fun n ↦ Eventually.of_forall fun x ↦ ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (japaneseBracket_nonneg x)]
      have h2 := mul_le_mul_of_nonneg_left (hF_abs n x)
        (mul_nonneg (abs_nonneg (f x)) (japaneseBracket_nonneg x))
      linarith
    · filter_upwards [hF_ae] with x hx
      exact (hx.const_mul (japaneseBracket x)).const_mul (f x)
  obtain ⟨n, hn⟩ := eventually_atTop.mp ((tendsto_order.mp htend_n).1
    ((∫ x, f x * (japaneseBracket x * g x)) - δ / 2) (by linarith))
  have hn' : (∫ x, f x * (japaneseBracket x * g x)) - δ / 2 <
      ∫ x, f x * (japaneseBracket x * F n x) := hn n le_rfl
  exact ⟨F n, hF_cd n, hF_supp n, hF_abs n, by linarith⟩

/-- Reduction of `∫ ⟨x⟩ |f x| ≤ M` to smooth compactly supported pairings with `|F| ≤ 1`. -/
theorem integral_japaneseBracket_abs_le_of_pairing {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemWeightedL1 1 f) {M : ℝ}
    (hpair : ∀ F : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ F → HasCompactSupport F → (∀ x, |F x| ≤ 1) →
      ∫ x, f x * (japaneseBracket x * F x) ≤ M) :
    ∫ x, japaneseBracket x * |f x| ≤ M := by
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  obtain ⟨F, hF_cd, hF_supp, hF_abs, hge⟩ := exists_smooth_compactSupport_pairing_ge hf hδ
  linarith [hpair F hF_cd hF_supp hF_abs]

end IntegrabilityAndDuality

end TauCeti.PDE
