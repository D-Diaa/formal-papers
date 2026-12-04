module

public import PaperLib.Analysis.ParabolicCauchyRegularity.ClassicalMomentEvolution
public import PaperLib.Analysis.ParabolicCauchyRegularity.WeightedSobolevDensity

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall

/-!
# Classical Weighted Gradient Grönwall Estimate on Compact Parameter Sets

Establishes the uniform-in-initial-data exponential Grönwall estimate for the Japanese-bracket
weighted $L^2$-gradient energy
$$\Phi(t) = \int_{\mathbb{R}^d} \langle v \rangle^\gamma \|\nabla_v w(t, v)\|^2 \, dv$$
of any exponentially decaying classical parabolic solution `ClassicalExpDecaySolution` whose ODE
trajectory $y([0, t])$ remains inside a fixed compact subset $K \subseteq U$.

The proof uses spatial difference quotients $\Delta_h^j w(s, v) = (w(s, v + h e_j) - w(s, v)) / h$
to avoid third-order spatial derivatives: differentiating the weighted energy of $\Delta_h^j w$
under the integral sign, integrating by parts via radial smooth cutoffs, cancelling the leading
second-order dissipation $-2 \lambda \langle v \rangle^\gamma \|\nabla \Delta_h^j w\|^2$ against
Young's inequality on the commutator and weight-gradient terms, integrating over $[0, r]$, summing
over $j \in \mathrm{Fin}\, d$, passing $h \to 0^+$ by dominated convergence, and invoking integral
Grönwall (`TauCeti.le_mul_exp_of_le_add_mul_integral`).

## Main declarations

- `TauCeti.PDE.exists_classical_weighted_grad_gronwall_const`: uniform exponential Grönwall bound
  for the weighted $L^2$-gradient energy of classical exponentially decaying solutions on compact
  parameter subsets $K \subseteq U$.
-/

@[expose] public section

namespace TauCeti.PDE

open Filter MeasureTheory Set TopologicalSpace
open PaperLib.Analysis.ParabolicCauchyRegularity
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

section ClassicalGradientGronwall

variable {d m : ℕ}

/-! ### 1. Coefficient Lipschitz, weight gradient, divergence, and Young helpers -/

private lemma norm_sub_toEuclideanLin_le_of_fderiv_le
    {M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {C_A : ℝ} (hCA : 0 ≤ C_A)
    (hM_cd : ∀ i j, ContDiff ℝ 1 (fun w ↦ M w i j))
    (hM_fd : ∀ i j w, ‖fderiv ℝ (fun z ↦ M z i j) w‖ ≤ C_A)
    (v δ ξ : EuclideanSpace ℝ (Fin d)) :
    ‖(M (v + δ)).toEuclideanLin ξ - (M v).toEuclideanLin ξ‖ ≤
      (d : ℝ) * C_A * ‖δ‖ * ‖ξ‖ := by
  have hentry : ∀ i j : Fin d, |M (v + δ) i j - M v i j| ≤ C_A * ‖δ‖ := fun i j ↦ by
    have hmvt := convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun w _ ↦ (hM_cd i j).differentiable one_ne_zero w)
      (fun w _ ↦ hM_fd i j w) (mem_univ v) (mem_univ (v + δ))
    simpa only [Real.norm_eq_abs, add_sub_cancel_left] using hmvt
  have hsq : ‖(M (v + δ)).toEuclideanLin ξ - (M v).toEuclideanLin ξ‖ ^ 2 ≤
      ((d : ℝ) * C_A * ‖δ‖ * ‖ξ‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin d, ‖((M (v + δ)).toEuclideanLin ξ - (M v).toEuclideanLin ξ) i‖ ^ 2
        = ∑ i : Fin d, (∑ j : Fin d, (M (v + δ) i j - M v i j) * ξ j) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Real.norm_eq_abs, sq_abs]
            congr 1
            simp only [PiLp.sub_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
              ← Finset.sum_sub_distrib, ← sub_mul]
      _ ≤ ∑ i : Fin d,
            (∑ j : Fin d, (M (v + δ) i j - M v i j) ^ 2) * (∑ j : Fin d, (ξ j) ^ 2) :=
            Finset.sum_le_sum fun i _ ↦
              Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
                (fun j ↦ M (v + δ) i j - M v i j) (fun j ↦ ξ j)
      _ ≤ ∑ _i : Fin d, ((d : ℝ) * (C_A * ‖δ‖) ^ 2) * ‖ξ‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hξ_sq : ∑ j : Fin d, (ξ j) ^ 2 = ‖ξ‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Real.norm_eq_abs, sq_abs]
            rw [hξ_sq]
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            calc ∑ j : Fin d, (M (v + δ) i j - M v i j) ^ 2
                ≤ ∑ _j : Fin d, (C_A * ‖δ‖) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
                    rw [← sq_abs]
                    exact pow_le_pow_left₀ (abs_nonneg _) (hentry i j) 2
              _ = (d : ℝ) * (C_A * ‖δ‖) ^ 2 := by
                    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      _ = ((d : ℝ) * C_A * ‖δ‖ * ‖ξ‖) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
  have hrhs_nn : 0 ≤ (d : ℝ) * C_A * ‖δ‖ * ‖ξ‖ := by positivity
  nlinarith [norm_nonneg ((M (v + δ)).toEuclideanLin ξ - (M v).toEuclideanLin ξ)]

private lemma contDiff_one_japaneseBracket_rpow (γ : ℝ) :
    ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin d) ↦ japaneseBracket z ^ γ) :=
  (contDiff_japaneseBracket.of_le (by simp)).rpow_const_of_ne fun z ↦ (japaneseBracket_pos z).ne'

private lemma norm_gradient_japaneseBracket_rpow_le {γ : ℝ} (hγ : 0 ≤ γ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖gradient (fun z ↦ japaneseBracket z ^ γ) v‖ ≤ γ * japaneseBracket v ^ γ := by
  have hjb_pos : 0 < japaneseBracket v := japaneseBracket_pos v
  have hfd_pow : HasDerivAt (fun r : ℝ ↦ r ^ γ) (γ * japaneseBracket v ^ (γ - 1))
      (japaneseBracket v) := by
    simpa only [one_mul] using
      (hasDerivAt_id' (japaneseBracket v)).rpow_const (p := γ) (Or.inl hjb_pos.ne')
  have hfd_jb : HasFDerivAt japaneseBracket (fderiv ℝ japaneseBracket v) v :=
    (contDiff_japaneseBracket.differentiable (by simp) v).hasFDerivAt
  have hcomp : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ japaneseBracket z ^ γ)
      ((γ * japaneseBracket v ^ (γ - 1)) • fderiv ℝ japaneseBracket v) v :=
    hfd_pow.comp_hasFDerivAt v hfd_jb
  rw [← (InnerProductSpace.toDual ℝ _).norm_map, toDual_gradient, hcomp.fderiv, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hγ (Real.rpow_nonneg hjb_pos.le (γ - 1)))]
  calc γ * japaneseBracket v ^ (γ - 1) * ‖fderiv ℝ japaneseBracket v‖
      ≤ γ * japaneseBracket v ^ (γ - 1) * 1 :=
        mul_le_mul_of_nonneg_left (norm_fderiv_japaneseBracket_le v)
          (mul_nonneg hγ (Real.rpow_nonneg hjb_pos.le (γ - 1)))
    _ = γ * japaneseBracket v ^ (γ - 1) := mul_one _
    _ ≤ γ * japaneseBracket v ^ γ :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (one_le_japaneseBracket v) (by linarith)) hγ

private lemma pointwiseDiv_diffQuot_apply
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {δ v : EuclideanSpace ℝ (Fin d)} {h : ℝ}
    (hF1 : DifferentiableAt ℝ F (v + δ)) (hF0 : DifferentiableAt ℝ F v) :
    pointwiseDiv (fun z ↦ h⁻¹ • (F (z + δ) - F z)) v =
      h⁻¹ * (pointwiseDiv F (v + δ) - pointwiseDiv F v) := by
  have htr : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ F (z + δ))
      (fderiv ℝ F (v + δ)) v := by
    have hc := hF1.hasFDerivAt.comp v ((hasFDerivAt_id v).add_const δ)
    simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using hc
  have hsub : HasFDerivAt (fun z ↦ F (z + δ) - F z) (fderiv ℝ F (v + δ) - fderiv ℝ F v) v :=
    htr.sub hF0.hasFDerivAt
  have hsmul : HasFDerivAt (fun z ↦ h⁻¹ • (F (z + δ) - F z))
      (h⁻¹ • (fderiv ℝ F (v + δ) - fderiv ℝ F v)) v := hsub.const_smul h⁻¹
  rw [pointwiseDiv_apply, pointwiseDiv_apply, pointwiseDiv_apply, hsmul.fderiv]
  change LinearMap.trace ℝ _ (h⁻¹ • ((fderiv ℝ F (v + δ)).toLinearMap -
    (fderiv ℝ F v).toLinearMap)) = _
  rw [map_smul, map_sub, smul_eq_mul]

private lemma pointwise_young_gradient_bound {lam Lam C_A γ : ℝ} {d : ℕ}
    (hlam : 0 < lam) (_hLam : 0 ≤ Lam) (hCA : 0 ≤ C_A) (hγ : 0 ≤ γ)
    {J a : ℝ} (hJ : 0 ≤ J)
    {p q gJ Ap DAq : EuclideanSpace ℝ (Fin d)}
    (hAp_low : lam * ‖p‖ ^ 2 ≤ inner ℝ p Ap)
    (hAp_up : ‖Ap‖ ≤ Lam * ‖p‖)
    (hDAq : ‖DAq‖ ≤ (d : ℝ) * C_A * ‖q‖)
    (hgJ : ‖gJ‖ ≤ γ * J) :
    -2 * inner ℝ (J • p + a • gJ) (Ap + DAq) ≤
      ((γ * Lam) ^ 2 / lam + γ * (d : ℝ) * C_A) * (J * a ^ 2) +
        (((d : ℝ) * C_A) ^ 2 / lam + γ * (d : ℝ) * C_A) * (J * ‖q‖ ^ 2) := by
  have hexp : inner ℝ (J • p + a • gJ) (Ap + DAq) =
      J * inner ℝ p Ap + J * inner ℝ p DAq +
        a * inner ℝ gJ Ap + a * inner ℝ gJ DAq := by
    rw [inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]
    ring
  have ht1 : -2 * (J * inner ℝ p Ap) ≤ -2 * lam * J * ‖p‖ ^ 2 := by nlinarith
  have ht2 : -2 * (J * inner ℝ p DAq) ≤
      lam * J * ‖p‖ ^ 2 + ((d : ℝ) * C_A) ^ 2 / lam * (J * ‖q‖ ^ 2) := by
    have hcs : -inner ℝ p DAq ≤ ‖p‖ * ((d : ℝ) * C_A * ‖q‖) :=
      calc -inner ℝ p DAq ≤ |inner ℝ p DAq| := neg_le_abs _
        _ ≤ ‖p‖ * ‖DAq‖ := abs_real_inner_le_norm p DAq
        _ ≤ ‖p‖ * ((d : ℝ) * C_A * ‖q‖) := mul_le_mul_of_nonneg_left hDAq (norm_nonneg p)
    have hyoung : 2 * (‖p‖ * ((d : ℝ) * C_A * ‖q‖)) ≤
        lam * ‖p‖ ^ 2 + ((d : ℝ) * C_A) ^ 2 / lam * ‖q‖ ^ 2 := by
      have hsq : 0 ≤ (lam * ‖p‖ - (d : ℝ) * C_A * ‖q‖) ^ 2 := sq_nonneg _
      have hmul : lam * (2 * (‖p‖ * ((d : ℝ) * C_A * ‖q‖))) ≤
          lam * (lam * ‖p‖ ^ 2 + ((d : ℝ) * C_A) ^ 2 / lam * ‖q‖ ^ 2) := by
        have hrew : lam * (((d : ℝ) * C_A) ^ 2 / lam * ‖q‖ ^ 2) =
            ((d : ℝ) * C_A * ‖q‖) ^ 2 := by
          field_simp [hlam.ne']
        nlinarith
      exact le_of_mul_le_mul_left hmul hlam
    nlinarith
  have ht3 : -2 * (a * inner ℝ gJ Ap) ≤
      lam * J * ‖p‖ ^ 2 + (γ * Lam) ^ 2 / lam * (J * a ^ 2) := by
    have hcs : -(a * inner ℝ gJ Ap) ≤ J * (γ * Lam * |a| * ‖p‖) :=
      calc -(a * inner ℝ gJ Ap) ≤ |a * inner ℝ gJ Ap| := neg_le_abs _
        _ = |a| * |inner ℝ gJ Ap| := abs_mul _ _
        _ ≤ |a| * (‖gJ‖ * ‖Ap‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm gJ Ap) (abs_nonneg a)
        _ ≤ |a| * ((γ * J) * (Lam * ‖p‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hgJ hAp_up (norm_nonneg Ap) (mul_nonneg hγ hJ)) (abs_nonneg a)
        _ = J * (γ * Lam * |a| * ‖p‖) := by ring
    have hyoung : 2 * (γ * Lam * |a| * ‖p‖) ≤
        lam * ‖p‖ ^ 2 + (γ * Lam) ^ 2 / lam * a ^ 2 := by
      have hsq : 0 ≤ (lam * ‖p‖ - γ * Lam * |a|) ^ 2 := sq_nonneg _
      have hmul : lam * (2 * (γ * Lam * |a| * ‖p‖)) ≤
          lam * (lam * ‖p‖ ^ 2 + (γ * Lam) ^ 2 / lam * a ^ 2) := by
        have hrew : lam * ((γ * Lam) ^ 2 / lam * a ^ 2) = (γ * Lam * |a|) ^ 2 := by
          rw [mul_pow (γ * Lam) |a|, sq_abs]
          field_simp [hlam.ne']
        nlinarith
      exact le_of_mul_le_mul_left hmul hlam
    nlinarith
  have ht4 : -2 * (a * inner ℝ gJ DAq) ≤
      γ * (d : ℝ) * C_A * (J * a ^ 2) + γ * (d : ℝ) * C_A * (J * ‖q‖ ^ 2) := by
    have hcs : -(a * inner ℝ gJ DAq) ≤ γ * (d : ℝ) * C_A * J * (|a| * ‖q‖) :=
      calc -(a * inner ℝ gJ DAq) ≤ |a * inner ℝ gJ DAq| := neg_le_abs _
        _ = |a| * |inner ℝ gJ DAq| := abs_mul _ _
        _ ≤ |a| * (‖gJ‖ * ‖DAq‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm gJ DAq) (abs_nonneg a)
        _ ≤ |a| * ((γ * J) * ((d : ℝ) * C_A * ‖q‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hgJ hDAq (norm_nonneg DAq) (mul_nonneg hγ hJ)) (abs_nonneg a)
        _ = γ * (d : ℝ) * C_A * J * (|a| * ‖q‖) := by ring
    have h2 : 2 * (|a| * ‖q‖) ≤ a ^ 2 + ‖q‖ ^ 2 := by
      have hsq : 0 ≤ (|a| - ‖q‖) ^ 2 := sq_nonneg _
      nlinarith [sq_abs a]
    have hcoeff_nn : 0 ≤ γ * (d : ℝ) * C_A * J := by positivity
    nlinarith
  rw [hexp]
  linarith

/-! ### 2. Continuity, differentiation, and spatial IBP for difference quotients -/

private lemma continuous_eval_time
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {T₁ : ℝ} {hT₁ : 0 < T₁}
    {a : Fin d → Fin d →
      TauCeti.HolderSpace (1 / 2 : ℝ≥0)
        (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
    {b : Fin d →
      TauCeti.HolderSpace (1 / 2 : ℝ≥0)
        (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {c : ℝ}
    (S : ClassicalExpDecaySolution (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
      (fun t v ↦ A (y t) v) g hT₁ a b x₀ c) (x : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun s ↦ S.w s x) := by
  have heq : (fun s ↦ S.w s x) = fun s ↦ Real.exp (-c * japaneseBracket (x - x₀)) *
      (TauCeti.ParabolicC2HolderSpace.valueL S.v)
        (TauCeti.ParabolicSpaceTime.slabMk x (Set.projIcc 0 T₁ hT₁.le s)) :=
    funext fun s ↦ S.w_def s x
  rw [heq]
  exact continuous_const.mul
    ((TauCeti.ParabolicC2HolderSpace.valueL S.v).continuous.comp
      (TauCeti.ParabolicSpaceTime.continuous_slabMk.comp
        (continuous_const.prodMk (continuous_projIcc (h := hT₁.le)))))

private lemma continuous_gradient_time
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {T₁ : ℝ} {hT₁ : 0 < T₁}
    {a : Fin d → Fin d →
      TauCeti.HolderSpace (1 / 2 : ℝ≥0)
        (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
    {b : Fin d →
      TauCeti.HolderSpace (1 / 2 : ℝ≥0)
        (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {c : ℝ}
    (S : ClassicalExpDecaySolution (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
      (fun t v ↦ A (y t) v) g hT₁ a b x₀ c) (x : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun s ↦ gradient (S.w s) x) := by
  set E : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ Real.exp (-c * japaneseBracket (z - x₀))
  have hE_diff : DifferentiableAt ℝ E x := by
    have hcd : ContDiff ℝ ∞ E :=
      Real.contDiff_exp.comp
        (contDiff_const.mul (contDiff_japaneseBracket.comp (contDiff_id.sub contDiff_const)))
    exact hcd.differentiable (by simp) x
  have hfd_eq : ∀ s : ℝ, fderiv ℝ (S.w s) x =
      E x • TauCeti.ParabolicC2HolderSpace.spatialFDerivL S.v
          (TauCeti.ParabolicSpaceTime.slabMk x (Set.projIcc 0 T₁ hT₁.le s)) +
        S.v (TauCeti.ParabolicSpaceTime.slabMk x (Set.projIcc 0 T₁ hT₁.le s)) •
          fderiv ℝ E x := fun s ↦ by
    have hw_eq : S.w s = fun z ↦
        E z * S.v (TauCeti.ParabolicSpaceTime.slabMk z (Set.projIcc 0 T₁ hT₁.le s)) :=
      funext fun z ↦ S.w_def s z
    have hv_fd := S.v.hasSpatialFDerivAt (Set.projIcc 0 T₁ hT₁.le s) x
    have hmul : HasFDerivAt (S.w s)
        (E x • TauCeti.ParabolicC2HolderSpace.spatialFDerivL S.v
            (TauCeti.ParabolicSpaceTime.slabMk x (Set.projIcc 0 T₁ hT₁.le s)) +
          S.v (TauCeti.ParabolicSpaceTime.slabMk x (Set.projIcc 0 T₁ hT₁.le s)) •
            fderiv ℝ E x) x := by
      rw [hw_eq]
      exact hE_diff.hasFDerivAt.mul hv_fd
    exact hmul.fderiv
  have hcont_fd : Continuous (fun s ↦ fderiv ℝ (S.w s) x) := by
    rw [show (fun s ↦ fderiv ℝ (S.w s) x) = fun s ↦
        E x • TauCeti.ParabolicC2HolderSpace.spatialFDerivL S.v
            (TauCeti.ParabolicSpaceTime.slabMk x (Set.projIcc 0 T₁ hT₁.le s)) +
          (TauCeti.ParabolicC2HolderSpace.valueL S.v)
            (TauCeti.ParabolicSpaceTime.slabMk x (Set.projIcc 0 T₁ hT₁.le s)) •
            fderiv ℝ E x from funext hfd_eq]
    have hslab : Continuous (fun s ↦
        TauCeti.ParabolicSpaceTime.slabMk x (Set.projIcc 0 T₁ hT₁.le s)) :=
      TauCeti.ParabolicSpaceTime.continuous_slabMk.comp
        (continuous_const.prodMk (continuous_projIcc (h := hT₁.le)))
    exact ((continuous_const (y := E x)).smul
      ((TauCeti.ParabolicC2HolderSpace.spatialFDerivL S.v).continuous.comp hslab)).add
      (((TauCeti.ParabolicC2HolderSpace.valueL S.v).continuous.comp hslab).smul continuous_const)
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp hcont_fd

private lemma contDiff_one_toEuclideanLin_gradient
    {M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hM : ∀ i j, ContDiff ℝ 1 (fun z ↦ M z i j)) (hw : ContDiff ℝ 2 w) :
    ContDiff ℝ 1 (fun z ↦ (M z).toEuclideanLin (gradient w z)) := by
  have hgrad_cd : ContDiff ℝ 1 (gradient w) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.contDiff.comp
      (hw.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2))
  have hexp : (fun z ↦ (M z).toEuclideanLin (gradient w z)) =
      fun z ↦ ∑ i : Fin d,
        (∑ j : Fin d, M z i j * gradient w z j) • EuclideanSpace.single i (1 : ℝ) := by
    funext z
    ext i
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hexp]
  exact ContDiff.sum fun i _ ↦
    (ContDiff.sum fun j _ ↦
      (hM i j).mul ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hgrad_cd)).smul contDiff_const

private lemma exp_neg_japaneseBracket_shift_le {δ : EuclideanSpace ℝ (Fin d)} (hδ : ‖δ‖ ≤ 1)
    (v : EuclideanSpace ℝ (Fin d)) :
    Real.exp (-japaneseBracket (v + δ)) ≤ Real.exp 1 * Real.exp (-japaneseBracket v) := by
  have hsub : |japaneseBracket (v + δ) - japaneseBracket v| ≤ ‖δ‖ := by
    simpa only [add_sub_cancel_left] using abs_japaneseBracket_sub_le (v + δ) v
  have hge : japaneseBracket v - 1 ≤ japaneseBracket (v + δ) := by
    linarith [(abs_le.mp hsub).1]
  calc Real.exp (-japaneseBracket (v + δ))
      ≤ Real.exp (1 - japaneseBracket v) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp 1 * Real.exp (-japaneseBracket v) := by
        rw [sub_eq_add_neg, Real.exp_add]

private lemma diffQuot_energy_hasDerivAt_and_ibp
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {T₁ : ℝ} {hT₁ : 0 < T₁}
    {a : Fin d → Fin d →
      TauCeti.HolderSpace (1 / 2 : ℝ≥0)
        (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
    {b : Fin d →
      TauCeti.HolderSpace (1 / 2 : ℝ≥0)
        (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
    (S : ClassicalExpDecaySolution (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
      (fun t v ↦ A (y t) v) g hT₁ a b 0 1)
    {Lam : ℝ} (hLam : 0 < Lam)
    (hA_op : ∀ s ∈ Set.Icc 0 T₁, ∀ v ξ, ‖(A (y s) v).toEuclideanLin ξ‖ ≤ Lam * ‖ξ‖)
    (hA_c1 : ∀ s ∈ Set.Icc 0 T₁, ∀ i j, ContDiff ℝ 1 (fun w ↦ A (y s) w i j))
    {γ : ℝ} (hγ : 0 ≤ γ) {δ : EuclideanSpace ℝ (Fin d)} (hδ : ‖δ‖ ≤ 1)
    {h : ℝ} (hh : 0 < h) :
    let Δ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s v ↦ (S.w s (v + δ) - S.w s v) / h
    let F : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun s z ↦ (A (y s) z).toEuclideanLin (gradient (S.w s) z)
    let Q : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun s v ↦ h⁻¹ • (F s (v + δ) - F s v)
    ContinuousOn (fun s ↦ ∫ v, japaneseBracket v ^ γ * Δ s v ^ 2) (Set.Icc 0 T₁) ∧
    ∀ s ∈ Set.Ioo 0 T₁,
      HasDerivAt (fun r ↦ ∫ v, japaneseBracket v ^ γ * Δ r v ^ 2)
        (-2 * ∫ v, inner ℝ (gradient (fun z ↦ japaneseBracket z ^ γ * Δ s z) v) (Q s v)) s := by
  intro Δ F Q
  have hΔ_bd : ∀ s ∈ Set.Icc 0 T₁, ∀ v,
      |Δ s v| ≤ (S.decayBound * (Real.exp 1 + 1) / h) *
        Real.exp (-japaneseBracket v) := fun s hs v ↦ by
    have h1 := S.abs_w_le s hs (v + δ)
    have h2 := S.abs_w_le s hs v
    simp only [sub_zero, neg_mul, one_mul] at h1 h2
    have hsh := exp_neg_japaneseBracket_shift_le hδ v
    dsimp only [Δ]
    rw [abs_div, abs_of_pos hh, div_le_iff₀ hh]
    calc |S.w s (v + δ) - S.w s v| ≤ |S.w s (v + δ)| + |S.w s v| := abs_sub _ _
      _ ≤ S.decayBound * Real.exp (-japaneseBracket (v + δ)) +
            S.decayBound * Real.exp (-japaneseBracket v) :=
          add_le_add h1 h2
      _ ≤ S.decayBound * (Real.exp 1 * Real.exp (-japaneseBracket v)) +
            S.decayBound * Real.exp (-japaneseBracket v) :=
          add_le_add (mul_le_mul_of_nonneg_left hsh S.decayBound_nonneg) le_rfl
      _ = (S.decayBound * (Real.exp 1 + 1) / h) * Real.exp (-japaneseBracket v) * h := by
          field_simp [hh.ne']
  have hQ_bd : ∀ s ∈ Set.Icc 0 T₁, ∀ v,
      ‖Q s v‖ ≤ (Lam * S.decayBound * (Real.exp 1 + 1) / h) * Real.exp (-japaneseBracket v) := by
    intro s hs v
    have hg1 := S.norm_gradient_le s hs (v + δ)
    have hg2 := S.norm_gradient_le s hs v
    simp only [sub_zero, neg_mul, one_mul] at hg1 hg2
    have hsh := exp_neg_japaneseBracket_shift_le hδ v
    dsimp only [Q, F]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh)]
    calc h⁻¹ * ‖(A (y s) (v + δ)).toEuclideanLin (gradient (S.w s) (v + δ)) -
          (A (y s) v).toEuclideanLin (gradient (S.w s) v)‖
        ≤ h⁻¹ * (‖(A (y s) (v + δ)).toEuclideanLin (gradient (S.w s) (v + δ))‖ +
            ‖(A (y s) v).toEuclideanLin (gradient (S.w s) v)‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_pos.mpr hh).le
      _ ≤ h⁻¹ * (Lam * (S.decayBound * (Real.exp 1 * Real.exp (-japaneseBracket v))) +
            Lam * (S.decayBound * Real.exp (-japaneseBracket v))) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (inv_pos.mpr hh).le
          · exact (hA_op s hs (v + δ) _).trans
              (mul_le_mul_of_nonneg_left
                (hg1.trans (mul_le_mul_of_nonneg_left hsh S.decayBound_nonneg)) hLam.le)
          · exact (hA_op s hs v _).trans (mul_le_mul_of_nonneg_left hg2 hLam.le)
      _ = (Lam * S.decayBound * (Real.exp 1 + 1) / h) * Real.exp (-japaneseBracket v) := by
          field_simp [hh.ne']
  have hΔ_grad_bd : ∀ s ∈ Set.Icc 0 T₁, ∀ v,
      ‖gradient (Δ s) v‖ ≤ (S.decayBound * (Real.exp 1 + 1) / h) *
        Real.exp (-japaneseBracket v) := by
    intro s hs v
    have htr : HasFDerivAt (fun z ↦ S.w s (z + δ)) (fderiv ℝ (S.w s) (v + δ)) v := by
      have hc := ((S.contDiff_two s hs).differentiable (by norm_num) (v + δ)).hasFDerivAt.comp v
        ((hasFDerivAt_id v).add_const δ)
      simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using hc
    have hfd : HasFDerivAt (Δ s) (h⁻¹ • (fderiv ℝ (S.w s) (v + δ) - fderiv ℝ (S.w s) v)) v := by
      have heq : Δ s = fun z ↦ h⁻¹ * (S.w s (z + δ) - S.w s z) := funext fun z ↦ by
        dsimp only [Δ]; ring
      rw [heq]
      exact (htr.sub ((S.contDiff_two s hs).differentiable (by norm_num) v).hasFDerivAt).const_mul
        h⁻¹
    have hg1 := S.norm_gradient_le s hs (v + δ)
    have hg2 := S.norm_gradient_le s hs v
    simp only [sub_zero, neg_mul, one_mul] at hg1 hg2
    rw [← (InnerProductSpace.toDual ℝ _).norm_map, toDual_gradient] at hg1 hg2
    have hsh := exp_neg_japaneseBracket_shift_le hδ v
    rw [← (InnerProductSpace.toDual ℝ _).norm_map, toDual_gradient, hfd.fderiv, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh)]
    calc h⁻¹ * ‖fderiv ℝ (S.w s) (v + δ) - fderiv ℝ (S.w s) v‖
        ≤ h⁻¹ * (‖fderiv ℝ (S.w s) (v + δ)‖ + ‖fderiv ℝ (S.w s) v‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_pos.mpr hh).le
      _ ≤ h⁻¹ * (S.decayBound * (Real.exp 1 * Real.exp (-japaneseBracket v)) +
            S.decayBound * Real.exp (-japaneseBracket v)) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (hg1.trans (mul_le_mul_of_nonneg_left hsh S.decayBound_nonneg)) hg2)
            (inv_pos.mpr hh).le
      _ = (S.decayBound * (Real.exp 1 + 1) / h) * Real.exp (-japaneseBracket v) := by
          field_simp [hh.ne']
  have hint_exp2 : Integrable
      (fun v : EuclideanSpace ℝ (Fin d) ↦ japaneseBracket v ^ γ * Real.exp (-2 * japaneseBracket v))
      volume := by
    simpa only [sub_zero] using
      integrable_japaneseBracket_rpow_mul_exp_neg (d := d) γ 2 (by norm_num) 0
  have hcont_E : ContinuousOn (fun s ↦ ∫ v, japaneseBracket v ^ γ * Δ s v ^ 2) (Set.Icc 0 T₁) := by
    rw [continuousOn_iff_continuous_domRestrict]
    set C₀ : ℝ := S.decayBound * (Real.exp 1 + 1) / h
    refine continuous_of_dominated
      (bound := fun v ↦ C₀ ^ 2 * (japaneseBracket v ^ γ * Real.exp (-2 * japaneseBracket v)))
      (fun s ↦ ((continuous_japaneseBracket_rpow γ).mul
        ((((((S.contDiff_two s.1 s.2).continuous.comp (continuous_id.add continuous_const)).sub
          (S.contDiff_two s.1 s.2).continuous).div_const h).pow 2))).aestronglyMeasurable)
      (fun s ↦ Eventually.of_forall fun v ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
          (Real.rpow_nonneg (japaneseBracket_nonneg v) γ) (sq_nonneg _))]
        have hsq : Δ s.1 v ^ 2 ≤ C₀ ^ 2 * Real.exp (-2 * japaneseBracket v) := by
          calc Δ s.1 v ^ 2 = |Δ s.1 v| ^ 2 := (sq_abs _).symm
            _ ≤ (C₀ * Real.exp (-japaneseBracket v)) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) (hΔ_bd s.1 s.2 v) 2
            _ = C₀ ^ 2 * Real.exp (-2 * japaneseBracket v) := by
                rw [mul_pow, sq (Real.exp _), ← Real.exp_add]; congr 2; ring
        calc japaneseBracket v ^ γ * Δ s.1 v ^ 2
            ≤ japaneseBracket v ^ γ * (C₀ ^ 2 * Real.exp (-2 * japaneseBracket v)) :=
              mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg (japaneseBracket_nonneg v) γ)
          _ = C₀ ^ 2 * (japaneseBracket v ^ γ * Real.exp (-2 * japaneseBracket v)) := by ring)
      (hint_exp2.const_mul (C₀ ^ 2))
      (Eventually.of_forall fun v ↦ by
        have hct : Continuous (fun s : Set.Icc 0 T₁ ↦ Δ s.1 v) :=
          (((continuous_eval_time S (v + δ)).sub (continuous_eval_time S v)).div_const h).comp
            continuous_subtype_val
        exact continuous_const.mul (hct.pow 2))
  refine ⟨hcont_E, fun s hs ↦ ?_⟩
  have hs_cc : s ∈ Set.Icc 0 T₁ := ⟨hs.1.le, hs.2.le⟩
  have hΔ_deriv : ∀ r ∈ Set.Ioo 0 T₁, ∀ v,
      HasDerivAt (fun τ ↦ Δ τ v) (pointwiseDiv (Q r) v) r ∧
      |pointwiseDiv (Q r) v| ≤ (S.decayBound * (Real.exp 1 + 1) / h) *
        Real.exp (-japaneseBracket v) := by
    intro r hr v
    have hr_cc : r ∈ Set.Icc 0 T₁ := ⟨hr.1.le, hr.2.le⟩
    have hd1 : HasDerivAt (fun τ ↦ S.w τ (v + δ)) (deriv (fun τ ↦ S.w τ (v + δ)) r) r :=
      (S.hw_classical.2.1 r hr (v + δ)).hasDerivAt
    have hd0 : HasDerivAt (fun τ ↦ S.w τ v) (deriv (fun τ ↦ S.w τ v) r) r :=
      (S.hw_classical.2.1 r hr v).hasDerivAt
    have hF_c1 : ContDiff ℝ 1 (F r) :=
      contDiff_one_toEuclideanLin_gradient (hA_c1 r hr_cc) (S.contDiff_two r hr_cc)
    have hdiv_eq : pointwiseDiv (Q r) v =
        (deriv (fun τ ↦ S.w τ (v + δ)) r - deriv (fun τ ↦ S.w τ v) r) / h := by
      have hp1 : pointwiseDiv (F r) (v + δ) = deriv (fun τ ↦ S.w τ (v + δ)) r :=
        (S.hw_classical.2.2.2.2.2 r hr (v + δ)).symm
      have hp0 : pointwiseDiv (F r) v = deriv (fun τ ↦ S.w τ v) r :=
        (S.hw_classical.2.2.2.2.2 r hr v).symm
      rw [pointwiseDiv_diffQuot_apply (hF_c1.differentiable one_ne_zero (v + δ))
        (hF_c1.differentiable one_ne_zero v), hp1, hp0]
      ring
    refine ⟨?_, ?_⟩
    · rw [hdiv_eq]
      exact (hd1.sub hd0).div_const h
    · rw [hdiv_eq, abs_div, abs_of_pos hh, div_le_iff₀ hh]
      have ht1 := S.abs_deriv_le r hr (v + δ)
      have ht0 := S.abs_deriv_le r hr v
      simp only [sub_zero, neg_mul, one_mul] at ht1 ht0
      have hsh := exp_neg_japaneseBracket_shift_le hδ v
      calc |deriv (fun τ ↦ S.w τ (v + δ)) r - deriv (fun τ ↦ S.w τ v) r|
          ≤ |deriv (fun τ ↦ S.w τ (v + δ)) r| + |deriv (fun τ ↦ S.w τ v) r| := abs_sub _ _
        _ ≤ S.decayBound * (Real.exp 1 * Real.exp (-japaneseBracket v)) +
              S.decayBound * Real.exp (-japaneseBracket v) :=
            add_le_add (ht1.trans (mul_le_mul_of_nonneg_left hsh S.decayBound_nonneg)) ht0
        _ = (S.decayBound * (Real.exp 1 + 1) / h) * Real.exp (-japaneseBracket v) * h := by
            field_simp [hh.ne']
  -- Step A: differentiate under the integral sign on (0, T₁)
  set C₀ : ℝ := S.decayBound * (Real.exp 1 + 1) / h
  have hQ_c1 : ContDiff ℝ 1 (Q s) := by
    have hF_c1 : ContDiff ℝ 1 (F s) :=
      contDiff_one_toEuclideanLin_gradient (hA_c1 s hs_cc) (S.contDiff_two s hs_cc)
    exact ((hF_c1.comp (contDiff_id.add contDiff_const)).sub hF_c1).const_smul h⁻¹
  have hΔ_c1 : ContDiff ℝ 1 (Δ s) := by
    have hw_c1 : ContDiff ℝ 1 (S.w s) := (S.contDiff_two s hs_cc).of_le one_le_two
    exact ((hw_c1.comp (contDiff_id.add contDiff_const)).sub hw_c1).div_const h
  have hdiff_int : HasDerivAt (fun r ↦ ∫ v, japaneseBracket v ^ γ * Δ r v ^ 2)
      (∫ v, 2 * japaneseBracket v ^ γ * Δ s v * pointwiseDiv (Q s) v) s := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun r v ↦ japaneseBracket v ^ γ * Δ r v ^ 2)
      (F' := fun r v ↦ 2 * japaneseBracket v ^ γ * Δ r v * pointwiseDiv (Q r) v)
      (s := Set.Ioo 0 T₁) (Ioo_mem_nhds hs.1 hs.2)
      (Filter.eventually_of_mem (Ioo_mem_nhds hs.1 hs.2) fun r hr ↦
        ((continuous_japaneseBracket_rpow γ).mul
          (((((S.contDiff_two r ⟨hr.1.le, hr.2.le⟩).continuous.comp
            (continuous_id.add continuous_const)).sub
            (S.contDiff_two r ⟨hr.1.le, hr.2.le⟩).continuous).div_const h).pow 2))
          |>.aestronglyMeasurable)
      ?_ ?_ ?_ (hint_exp2.const_mul (2 * C₀ ^ 2)) ?_).2
    · refine (hint_exp2.const_mul (C₀ ^ 2)).mono'
        (((continuous_japaneseBracket_rpow γ).mul (hΔ_c1.continuous.pow 2)).aestronglyMeasurable)
        (Eventually.of_forall fun v ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
        (Real.rpow_nonneg (japaneseBracket_nonneg v) γ) (sq_nonneg _))]
      have hsq : Δ s v ^ 2 ≤ C₀ ^ 2 * Real.exp (-2 * japaneseBracket v) := by
        calc Δ s v ^ 2 = |Δ s v| ^ 2 := (sq_abs _).symm
          _ ≤ (C₀ * Real.exp (-japaneseBracket v)) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) (hΔ_bd s hs_cc v) 2
          _ = C₀ ^ 2 * Real.exp (-2 * japaneseBracket v) := by
              rw [mul_pow, sq (Real.exp _), ← Real.exp_add]; congr 2; ring
      calc japaneseBracket v ^ γ * Δ s v ^ 2
          ≤ japaneseBracket v ^ γ * (C₀ ^ 2 * Real.exp (-2 * japaneseBracket v)) :=
            mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg (japaneseBracket_nonneg v) γ)
        _ = C₀ ^ 2 * (japaneseBracket v ^ γ * Real.exp (-2 * japaneseBracket v)) := by ring
    · exact (((continuous_const.mul (continuous_japaneseBracket_rpow γ)).mul
        hΔ_c1.continuous).mul (continuous_pointwiseDiv_of_contDiff_one hQ_c1)).aestronglyMeasurable
    · refine Eventually.of_forall fun v r hr ↦ ?_
      have hr_cc : r ∈ Set.Icc 0 T₁ := ⟨hr.1.le, hr.2.le⟩
      have h1 := hΔ_bd r hr_cc v
      have h2 := (hΔ_deriv r hr v).2
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_nonneg (Real.rpow_nonneg (japaneseBracket_nonneg v) γ)]
      calc 2 * japaneseBracket v ^ γ * |Δ r v| * |pointwiseDiv (Q r) v|
          ≤ 2 * japaneseBracket v ^ γ * (C₀ * Real.exp (-japaneseBracket v)) *
              (C₀ * Real.exp (-japaneseBracket v)) := by
            have hnn1 : 0 ≤ C₀ * Real.exp (-japaneseBracket v) := by
              dsimp only [C₀]; have := S.decayBound_nonneg; positivity
            exact mul_le_mul
              (mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num)
                (Real.rpow_nonneg (japaneseBracket_nonneg v) γ)))
              h2 (abs_nonneg _) (mul_nonneg (mul_nonneg (by norm_num)
                (Real.rpow_nonneg (japaneseBracket_nonneg v) γ)) hnn1)
        _ = 2 * C₀ ^ 2 * (japaneseBracket v ^ γ * Real.exp (-2 * japaneseBracket v)) := by
            have hexp : Real.exp (-japaneseBracket v) * Real.exp (-japaneseBracket v) =
                Real.exp (-2 * japaneseBracket v) := by
              rw [← Real.exp_add]; congr 1; ring
            calc 2 * japaneseBracket v ^ γ * (C₀ * Real.exp (-japaneseBracket v)) *
                  (C₀ * Real.exp (-japaneseBracket v))
                = 2 * C₀ ^ 2 * (japaneseBracket v ^ γ *
                    (Real.exp (-japaneseBracket v) * Real.exp (-japaneseBracket v))) := by ring
              _ = 2 * C₀ ^ 2 * (japaneseBracket v ^ γ * Real.exp (-2 * japaneseBracket v)) := by
                  rw [hexp]
    · refine Eventually.of_forall fun v r hr ↦ ?_
      have hsq : HasDerivAt (fun τ ↦ Δ τ v ^ 2) (2 * Δ r v * pointwiseDiv (Q r) v) r := by
        have hc := (hasDerivAt_pow 2 (Δ r v)).comp r (hΔ_deriv r hr v).1
        exact (hc.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
          (by simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat])
      exact (hsq.const_mul (japaneseBracket v ^ γ)).congr_deriv (by ring)
  -- Step B: spatial IBP via radialCutoff
  have hibp : (∫ v, 2 * japaneseBracket v ^ γ * Δ s v * pointwiseDiv (Q s) v) =
      -2 * ∫ v, inner ℝ (gradient (fun z ↦ japaneseBracket z ^ γ * Δ s z) v) (Q s v) := by
    set ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ japaneseBracket z ^ γ * Δ s z
    have hψ_c1 : ContDiff ℝ 1 ψ := (contDiff_one_japaneseBracket_rpow γ).mul hΔ_c1
    have hR_eq : ∀ n : ℕ,
        (∫ v, radialCutoff ((n : ℝ) + 1) v * ψ v * pointwiseDiv (Q s) v) =
          -(∫ v, radialCutoff ((n : ℝ) + 1) v * inner ℝ (gradient ψ v) (Q s v) +
            ψ v * inner ℝ (gradient (radialCutoff ((n : ℝ) + 1)) v) (Q s v)) := fun n ↦ by
      set R : ℝ := (n : ℝ) + 1
      have hR : 0 < R := by positivity
      have hV_c1 : ContDiff ℝ 1 (fun v ↦ (radialCutoff R v * ψ v) • Q s v) :=
        (((contDiff_radialCutoff R).of_le (by simp)).mul hψ_c1).smul hQ_c1
      have hV_cpt : HasCompactSupport (fun v ↦ (radialCutoff R v * ψ v) • Q s v) :=
        ((hasCompactSupport_radialCutoff hR).mul_right).smul_right
      have hdiv0 := integral_pointwiseDiv_eq_zero_of_compactSupport hV_c1 hV_cpt
      have hpw : ∀ v, pointwiseDiv (fun w ↦ (radialCutoff R w * ψ w) • Q s w) v =
          radialCutoff R v * ψ v * pointwiseDiv (Q s) v +
          (radialCutoff R v * inner ℝ (gradient ψ v) (Q s v) +
            ψ v * inner ℝ (gradient (radialCutoff R) v) (Q s v)) := fun v ↦ by
        rw [pointwiseDiv_smul_apply
          ((((contDiff_radialCutoff R).of_le (by simp)).mul hψ_c1).differentiable one_ne_zero v)
          (hQ_c1.differentiable one_ne_zero v)]
        have hfd_r := ((contDiff_radialCutoff R).differentiable (by simp) v).hasFDerivAt
        have hfd_ψ := (hψ_c1.differentiable one_ne_zero v).hasFDerivAt
        have hgrad_prod : gradient (fun w ↦ radialCutoff R w * ψ w) v =
            radialCutoff R v • gradient ψ v + ψ v • gradient (radialCutoff R) v := by
          apply (InnerProductSpace.toDual ℝ _).injective
          have hmul : HasFDerivAt (fun w ↦ radialCutoff R w * ψ w)
              (radialCutoff R v • fderiv ℝ ψ v + ψ v • fderiv ℝ (radialCutoff R) v) v :=
            hfd_r.mul hfd_ψ
          simp only [map_add, map_smul, toDual_gradient, hmul.fderiv]
        rw [hgrad_prod, inner_add_left, real_inner_smul_left, real_inner_smul_left]
        ring
      have hi1 : Integrable (fun v ↦ radialCutoff R v * ψ v * pointwiseDiv (Q s) v) volume :=
        (((((contDiff_radialCutoff R).continuous.mul hψ_c1.continuous).mul
          (continuous_pointwiseDiv_of_contDiff_one hQ_c1))).integrable_of_hasCompactSupport
          (((hasCompactSupport_radialCutoff hR).mul_right).mul_right))
      have hi2 : Integrable (fun v ↦ radialCutoff R v * inner ℝ (gradient ψ v) (Q s v) +
          ψ v * inner ℝ (gradient (radialCutoff R) v) (Q s v)) volume := by
        have hgrad_ψ_c : Continuous (gradient ψ) :=
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
            (hψ_c1.continuous_fderiv one_ne_zero)
        have hgrad_r_c : Continuous (gradient (radialCutoff (d := d) R)) :=
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
            ((contDiff_radialCutoff (d := d) R).continuous_fderiv (by simp))
        refine (((contDiff_radialCutoff R).continuous.mul
            (hgrad_ψ_c.inner hQ_c1.continuous)).integrable_of_hasCompactSupport
            ((hasCompactSupport_radialCutoff hR).mul_right)).add ?_
        have hcpt_g : HasCompactSupport (gradient (radialCutoff (d := d) R)) :=
          (hasCompactSupport_radialCutoff hR).fderiv (𝕜 := ℝ) |>.comp_left
            (map_zero (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm)
        have hcpt_in : HasCompactSupport (fun v : EuclideanSpace ℝ (Fin d) ↦
            ψ v * inner ℝ (gradient (radialCutoff R) v) (Q s v)) :=
          (hcpt_g.mono' fun v hv ↦
            subset_closure fun h0 ↦ hv (by simp [h0]))
        exact (hψ_c1.continuous.mul
          (hgrad_r_c.inner hQ_c1.continuous)).integrable_of_hasCompactSupport hcpt_in
      rw [show (∫ v, pointwiseDiv (fun w ↦ (radialCutoff R w * ψ w) • Q s w) v) =
          (∫ v, radialCutoff R v * ψ v * pointwiseDiv (Q s) v) +
          (∫ v, radialCutoff R v * inner ℝ (gradient ψ v) (Q s v) +
            ψ v * inner ℝ (gradient (radialCutoff R) v) (Q s v)) from by
        rw [← integral_add hi1 hi2]
        exact integral_congr_ae (Eventually.of_forall hpw)] at hdiv0
      linarith
    -- Pass n → ∞ via DCT on both sides
    have hlhs_tend : Tendsto
        (fun n : ℕ ↦ ∫ v, radialCutoff ((n : ℝ) + 1) v * ψ v * pointwiseDiv (Q s) v)
        atTop (𝓝 (∫ v, ψ v * pointwiseDiv (Q s) v)) := by
      refine tendsto_integral_of_dominated_convergence
        (bound := fun v ↦ C₀ ^ 2 * (japaneseBracket v ^ γ * Real.exp (-2 * japaneseBracket v)))
        (fun n ↦ ((((contDiff_radialCutoff ((n : ℝ) + 1)).continuous.mul hψ_c1.continuous).mul
          (continuous_pointwiseDiv_of_contDiff_one hQ_c1))).aestronglyMeasurable)
        (hint_exp2.const_mul (C₀ ^ 2)) (fun n ↦ Eventually.of_forall fun v ↦ ?_)
        (Eventually.of_forall fun v ↦ ?_)
      · rw [Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (radialCutoff_nonneg ((n : ℝ) + 1) v)]
        have h1 := hΔ_bd s hs_cc v
        have h2 := (hΔ_deriv s hs v).2
        have hnn_c : 0 ≤ C₀ * Real.exp (-japaneseBracket v) := by
          dsimp only [C₀]; have := S.decayBound_nonneg; positivity
        have hψ_abs : |ψ v| ≤ japaneseBracket v ^ γ * (C₀ * Real.exp (-japaneseBracket v)) := by
          dsimp only [ψ]
          rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (japaneseBracket_nonneg v) γ)]
          exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (japaneseBracket_nonneg v) γ)
        calc radialCutoff ((n : ℝ) + 1) v * |ψ v| * |pointwiseDiv (Q s) v|
            ≤ 1 * (japaneseBracket v ^ γ * (C₀ * Real.exp (-japaneseBracket v))) *
                (C₀ * Real.exp (-japaneseBracket v)) :=
              mul_le_mul
                (mul_le_mul (radialCutoff_le_one _ v) hψ_abs (abs_nonneg _) zero_le_one)
                h2 (abs_nonneg _)
                (mul_nonneg zero_le_one
                  (mul_nonneg (Real.rpow_nonneg (japaneseBracket_nonneg v) γ) hnn_c))
          _ = C₀ ^ 2 * (japaneseBracket v ^ γ * Real.exp (-2 * japaneseBracket v)) := by
              have hexp : Real.exp (-japaneseBracket v) * Real.exp (-japaneseBracket v) =
                  Real.exp (-2 * japaneseBracket v) := by
                rw [← Real.exp_add]; congr 1; ring
              calc 1 * (japaneseBracket v ^ γ * (C₀ * Real.exp (-japaneseBracket v))) *
                    (C₀ * Real.exp (-japaneseBracket v))
                  = C₀ ^ 2 * (japaneseBracket v ^ γ *
                      (Real.exp (-japaneseBracket v) * Real.exp (-japaneseBracket v))) := by ring
                _ = C₀ ^ 2 * (japaneseBracket v ^ γ * Real.exp (-2 * japaneseBracket v)) := by
                    rw [hexp]
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop (Nat.ceil ‖v‖)] with n hn
        have hle : ‖v‖ ≤ (n : ℝ) + 1 :=
          (Nat.le_ceil ‖v‖).trans (by exact_mod_cast (hn.trans (Nat.le_succ n)))
        rw [radialCutoff_eq_one_of_norm_le (by positivity) hle, one_mul]
    obtain ⟨C_b, hCb_nn, hgrad_b⟩ := exists_bound_gradient_radialCutoff d
    have hgrad_ψ_bd : ∀ v, ‖gradient ψ v‖ ≤
        ((1 + γ) * C₀) * (japaneseBracket v ^ γ * Real.exp (-japaneseBracket v)) := fun v ↦ by
      have hfd_jb :=
        ((contDiff_one_japaneseBracket_rpow γ).differentiable one_ne_zero v).hasFDerivAt
      have hfd_Δ := (hΔ_c1.differentiable one_ne_zero v).hasFDerivAt
      have hgrad_eq : gradient ψ v =
          japaneseBracket v ^ γ • gradient (Δ s) v +
            Δ s v • gradient (fun z ↦ japaneseBracket z ^ γ) v := by
        apply (InnerProductSpace.toDual ℝ _).injective
        have hmul : HasFDerivAt ψ
            (japaneseBracket v ^ γ • fderiv ℝ (Δ s) v +
              Δ s v • fderiv ℝ (fun z ↦ japaneseBracket z ^ γ) v) v := hfd_jb.mul hfd_Δ
        simp only [map_add, map_smul, toDual_gradient, hmul.fderiv]
      rw [hgrad_eq]
      calc ‖japaneseBracket v ^ γ • gradient (Δ s) v +
              Δ s v • gradient (fun z ↦ japaneseBracket z ^ γ) v‖
          ≤ ‖japaneseBracket v ^ γ • gradient (Δ s) v‖ +
              ‖Δ s v • gradient (fun z ↦ japaneseBracket z ^ γ) v‖ := norm_add_le _ _
        _ = japaneseBracket v ^ γ * ‖gradient (Δ s) v‖ +
              |Δ s v| * ‖gradient (fun z ↦ japaneseBracket z ^ γ) v‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg (Real.rpow_nonneg (japaneseBracket_nonneg v) γ)]
        _ ≤ japaneseBracket v ^ γ * (C₀ * Real.exp (-japaneseBracket v)) +
              (C₀ * Real.exp (-japaneseBracket v)) * (γ * japaneseBracket v ^ γ) :=
            add_le_add
              (mul_le_mul_of_nonneg_left (hΔ_grad_bd s hs_cc v)
                (Real.rpow_nonneg (japaneseBracket_nonneg v) γ))
              (mul_le_mul (hΔ_bd s hs_cc v) (norm_gradient_japaneseBracket_rpow_le hγ v)
                (norm_nonneg _) (by dsimp only [C₀]; have := S.decayBound_nonneg; positivity))
        _ = ((1 + γ) * C₀) * (japaneseBracket v ^ γ * Real.exp (-japaneseBracket v)) := by ring
    have hrhs_tend : Tendsto
        (fun n : ℕ ↦ -(∫ v, radialCutoff ((n : ℝ) + 1) v * inner ℝ (gradient ψ v) (Q s v) +
          ψ v * inner ℝ (gradient (radialCutoff ((n : ℝ) + 1)) v) (Q s v)))
        atTop (𝓝 (-(∫ v, inner ℝ (gradient ψ v) (Q s v)))) := by
      refine Tendsto.neg ?_
      set K_bd : ℝ := (1 + γ + C_b) * (Lam * C₀ ^ 2)
      refine tendsto_integral_of_dominated_convergence
        (bound := fun v ↦ K_bd * (japaneseBracket v ^ γ * Real.exp (-2 * japaneseBracket v)))
        (fun n ↦ by
          have hgrad_ψ_c : Continuous (gradient ψ) :=
            (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
              (hψ_c1.continuous_fderiv one_ne_zero)
          have hgrad_r_c : Continuous (gradient (radialCutoff (d := d) ((n : ℝ) + 1))) :=
            (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
              ((contDiff_radialCutoff (d := d) ((n : ℝ) + 1)).continuous_fderiv (by simp))
          exact (((contDiff_radialCutoff ((n : ℝ) + 1)).continuous.mul
              (hgrad_ψ_c.inner hQ_c1.continuous)).add
            (hψ_c1.continuous.mul (hgrad_r_c.inner hQ_c1.continuous))).aestronglyMeasurable)
        (hint_exp2.const_mul K_bd) (fun n ↦ Eventually.of_forall fun v ↦ ?_)
        (Eventually.of_forall fun v ↦ ?_)
      · have hC₀_nn : 0 ≤ C₀ := by dsimp only [C₀]; have := S.decayBound_nonneg; positivity
        have hQ_v : ‖Q s v‖ ≤ (Lam * C₀) * Real.exp (-japaneseBracket v) := by
          have h := hQ_bd s hs_cc v
          dsimp only [C₀]
          convert h using 1; ring
        have hjb_nn : 0 ≤ japaneseBracket v ^ γ := Real.rpow_nonneg (japaneseBracket_nonneg v) γ
        have ht1 : |radialCutoff ((n : ℝ) + 1) v * inner ℝ (gradient ψ v) (Q s v)| ≤
            ((1 + γ) * (Lam * C₀ ^ 2)) *
              (japaneseBracket v ^ γ * Real.exp (-2 * japaneseBracket v)) := by
          rw [abs_mul, abs_of_nonneg (radialCutoff_nonneg _ v)]
          calc radialCutoff ((n : ℝ) + 1) v * |inner ℝ (gradient ψ v) (Q s v)|
              ≤ 1 * (‖gradient ψ v‖ * ‖Q s v‖) :=
                mul_le_mul (radialCutoff_le_one _ v) (abs_real_inner_le_norm _ _)
                  (abs_nonneg _) zero_le_one
            _ ≤ 1 * (((1 + γ) * C₀ * (japaneseBracket v ^ γ * Real.exp (-japaneseBracket v))) *
                  ((Lam * C₀) * Real.exp (-japaneseBracket v))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul (hgrad_ψ_bd v) hQ_v (norm_nonneg _) (by positivity)) zero_le_one
            _ = ((1 + γ) * (Lam * C₀ ^ 2)) *
                  (japaneseBracket v ^ γ * Real.exp (-2 * japaneseBracket v)) := by
                have hexp : Real.exp (-japaneseBracket v) * Real.exp (-japaneseBracket v) =
                    Real.exp (-2 * japaneseBracket v) := by
                  rw [← Real.exp_add]; congr 1; ring
                calc 1 * ((1 + γ) * C₀ * (japaneseBracket v ^ γ * Real.exp (-japaneseBracket v)) *
                      (Lam * C₀ * Real.exp (-japaneseBracket v)))
                    = ((1 + γ) * (Lam * C₀ ^ 2)) * (japaneseBracket v ^ γ *
                        (Real.exp (-japaneseBracket v) * Real.exp (-japaneseBracket v))) := by ring
                  _ = _ := by rw [hexp]
        have ht2 : |ψ v * inner ℝ (gradient (radialCutoff ((n : ℝ) + 1)) v) (Q s v)| ≤
            (C_b * (Lam * C₀ ^ 2)) *
              (japaneseBracket v ^ γ * Real.exp (-2 * japaneseBracket v)) := by
          rw [abs_mul]
          have hgr_le : ‖gradient (radialCutoff ((n : ℝ) + 1)) v‖ ≤ C_b :=
            (hgrad_b (by positivity) v).trans (div_le_self hCb_nn (by linarith))
          have hψ_abs : |ψ v| ≤ japaneseBracket v ^ γ * (C₀ * Real.exp (-japaneseBracket v)) := by
            dsimp only [ψ]
            rw [abs_mul, abs_of_nonneg hjb_nn]
            exact mul_le_mul_of_nonneg_left (hΔ_bd s hs_cc v) hjb_nn
          calc |ψ v| * |inner ℝ (gradient (radialCutoff ((n : ℝ) + 1)) v) (Q s v)|
              ≤ (japaneseBracket v ^ γ * (C₀ * Real.exp (-japaneseBracket v))) *
                  (C_b * (Lam * C₀ * Real.exp (-japaneseBracket v))) :=
                mul_le_mul hψ_abs
                  ((abs_real_inner_le_norm _ _).trans
                    (mul_le_mul hgr_le hQ_v (norm_nonneg _) hCb_nn))
                  (abs_nonneg _) (by positivity)
            _ = (C_b * (Lam * C₀ ^ 2)) *
                  (japaneseBracket v ^ γ * Real.exp (-2 * japaneseBracket v)) := by
                have hexp : Real.exp (-japaneseBracket v) * Real.exp (-japaneseBracket v) =
                    Real.exp (-2 * japaneseBracket v) := by
                  rw [← Real.exp_add]; congr 1; ring
                calc japaneseBracket v ^ γ * (C₀ * Real.exp (-japaneseBracket v)) *
                      (C_b * (Lam * C₀ * Real.exp (-japaneseBracket v)))
                    = (C_b * (Lam * C₀ ^ 2)) * (japaneseBracket v ^ γ *
                        (Real.exp (-japaneseBracket v) * Real.exp (-japaneseBracket v))) := by ring
                  _ = _ := by rw [hexp]
        rw [Real.norm_eq_abs]
        calc |radialCutoff ((n : ℝ) + 1) v * inner ℝ (gradient ψ v) (Q s v) +
                ψ v * inner ℝ (gradient (radialCutoff ((n : ℝ) + 1)) v) (Q s v)|
            ≤ |radialCutoff ((n : ℝ) + 1) v * inner ℝ (gradient ψ v) (Q s v)| +
                |ψ v * inner ℝ (gradient (radialCutoff ((n : ℝ) + 1)) v) (Q s v)| := abs_add_le _ _
          _ ≤ _ := add_le_add ht1 ht2
          _ = K_bd * (japaneseBracket v ^ γ * Real.exp (-2 * japaneseBracket v)) := by
              dsimp only [K_bd]; ring
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop (Nat.ceil ‖v‖ + 1)] with n hn
        have hlt : ‖v‖ < (n : ℝ) + 1 := by
          have h1 : ‖v‖ ≤ (Nat.ceil ‖v‖ : ℝ) := Nat.le_ceil ‖v‖
          have h2 : (Nat.ceil ‖v‖ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        have hrad1 : radialCutoff ((n : ℝ) + 1) v = 1 :=
          radialCutoff_eq_one_of_norm_le (by positivity) hlt.le
        have hgrad0 : gradient (radialCutoff ((n : ℝ) + 1)) v = 0 := by
          have hev : radialCutoff ((n : ℝ) + 1) =ᶠ[𝓝 v] fun _ ↦ (1 : ℝ) :=
            Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds
              (show v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((n : ℝ) + 1) by
                simpa [Metric.mem_ball, dist_zero_right] using hlt)) fun w hw ↦
              radialCutoff_eq_one_of_norm_le (by positivity)
                ((by simpa only [Metric.mem_ball, dist_zero_right] using hw :
                  ‖w‖ < (n : ℝ) + 1).le)
          rw [hev.gradient_eq, gradient_fun_const]
        rw [hrad1, hgrad0, one_mul, inner_zero_left, mul_zero, add_zero]
    have huniq := tendsto_nhds_unique (hlhs_tend.congr fun n ↦ hR_eq n) hrhs_tend
    calc (∫ v, 2 * japaneseBracket v ^ γ * Δ s v * pointwiseDiv (Q s) v)
        = 2 * ∫ v, ψ v * pointwiseDiv (Q s) v := by
            rw [← integral_const_mul]
            refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
            dsimp only [ψ]; ring
      _ = -2 * ∫ v, inner ℝ (gradient ψ v) (Q s v) := by rw [huniq]; ring
  rw [hibp] at hdiff_int
  exact hdiff_int

/-! ### 3. Main classical weighted gradient Grönwall theorem -/

/-- **Classical weighted gradient Grönwall estimate on compact parameter subsets**: for every
compact subset $K \subseteq U$ and every $\gamma \ge 0$, there exists a constant $C_K \ge 0$
(depending only on $d, \gamma, K$, and the diffusion tensor $A$) such that every exponentially
decaying classical solution `S` (`ClassicalExpDecaySolution`) for `fun t v ↦ A (y t) v` whose ODE
trajectory stays inside $K$ on $[0, t]$ obeys
$$\int_{\mathbb{R}^d} \langle v \rangle^\gamma \|\nabla_v (S.w\, t)(v)\|^2 \, dv
  \le e^{C_K t} \int_{\mathbb{R}^d} \langle v \rangle^\gamma \|\nabla_v g(v)\|^2 \, dv.$$ -/
theorem exists_classical_weighted_grad_gronwall_const
    {U K : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {B : (EuclideanSpace ℝ (Fin d) → ℝ) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hsys : IsAdmissibleParabolicODESystem U A B)
    {γ : ℝ} (hγ : 0 ≤ γ) (hKU : K ⊆ U) (hK : IsCompact K) :
    ∃ C_K ≥ 0,
      ∀ {u₀ g : EuclideanSpace ℝ (Fin d) → ℝ} {y₀ : EuclideanSpace ℝ (Fin m)}
        {T T₁ : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
        {y : ℝ → EuclideanSpace ℝ (Fin m)},
        IsRegularParabolicODESolutionOn U A B u₀ y₀ T u y →
        ∀ {hT₁_pos : 0 < T₁}, T₁ < T →
        ∀ {a : Fin d → Fin d →
          TauCeti.HolderSpace (1 / 2 : ℝ≥0)
            (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
          {b : Fin d →
          TauCeti.HolderSpace (1 / 2 : ℝ≥0)
            (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
          (S : ClassicalExpDecaySolution (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
            (fun t v ↦ A (y t) v) g hT₁_pos a b 0 1)
          {t : ℝ}, t ∈ Set.Icc 0 T₁ → (∀ s ∈ Set.Icc 0 t, y s ∈ K) →
        ∫ v, japaneseBracket v ^ γ * ‖gradient (S.w t) v‖ ^ 2 ≤
          Real.exp (C_K * t) *
            ∫ v, japaneseBracket v ^ γ * ‖gradient g v‖ ^ 2 := by
  obtain ⟨lam, Lam₀, hlam, _, hellip⟩ := hsys.2.2.1.2.2.1 K hKU hK
  obtain ⟨Lam, hLam, hA_opK⟩ := hsys.2.2.1.norm_toEuclideanLin_le hKU hK
  obtain ⟨C_A, hCA, hA_derK⟩ := hsys.2.2.1.2.2.2 K hKU hK
  set C_a : ℝ := (γ * Lam) ^ 2 / lam + γ * (d : ℝ) * C_A
  set C_b : ℝ := ((d : ℝ) * C_A) ^ 2 / lam + γ * (d : ℝ) * C_A
  set C_K : ℝ := C_a + (d : ℝ) * C_b
  have hCa_nn : 0 ≤ C_a := by dsimp only [C_a]; positivity
  have hCb_nn : 0 ≤ C_b := by dsimp only [C_b]; positivity
  have hCK_nn : 0 ≤ C_K := by dsimp only [C_K]; positivity
  refine ⟨C_K, hCK_nn, ?_⟩
  intro u₀ g y₀ T T₁ u y hsol hT₁_pos hT₁_lt a b S t ht hyK
  by_cases ht0 : t = 0
  · subst ht0
    have hgw : S.w 0 = g := funext S.w_zero
    rw [hgw, mul_zero, Real.exp_zero, one_mul]
  have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
  obtain ⟨Lam_s, _, hLam_s, _, hA_op_s, _, _, hA_c1_s⟩ :=
    exists_slab_A_bounds hsys.2.2.1 (hsol.continuousOn_ode.mono (Set.Icc_subset_Ico_right hT₁_lt))
      (fun s hs ↦ hsol.2.2.2.1 s ⟨hs.1, hs.2.trans_lt hT₁_lt⟩)
  have hint_exp2 : Integrable
      (fun v : EuclideanSpace ℝ (Fin d) ↦ japaneseBracket v ^ γ * Real.exp (-2 * japaneseBracket v))
      volume := by
    simpa only [sub_zero] using
      integrable_japaneseBracket_rpow_mul_exp_neg (d := d) γ 2 (by norm_num) 0
  set Φ : ℝ → ℝ := fun s ↦ ∫ v, japaneseBracket v ^ γ * ‖gradient (S.w s) v‖ ^ 2
  have hΦ_int : ∀ s ∈ Set.Icc 0 T₁,
      Integrable (fun v ↦ japaneseBracket v ^ γ * ‖gradient (S.w s) v‖ ^ 2) volume := fun s hs ↦ by
    refine (hint_exp2.const_mul (S.decayBound ^ 2)).mono'
      (((continuous_japaneseBracket_rpow γ).mul
        (((InnerProductSpace.toDual ℝ _).symm.continuous.comp
          ((S.contDiff_two s hs).continuous_fderiv
            (by norm_num))).norm.pow 2)).aestronglyMeasurable)
      (Eventually.of_forall fun v ↦ ?_)
    have hg := S.norm_gradient_le s hs v
    simp only [sub_zero, neg_mul, one_mul] at hg
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
      (Real.rpow_nonneg (japaneseBracket_nonneg v) γ) (sq_nonneg _))]
    have hsq : ‖gradient (S.w s) v‖ ^ 2 ≤ S.decayBound ^ 2 * Real.exp (-2 * japaneseBracket v) := by
      calc ‖gradient (S.w s) v‖ ^ 2 ≤ (S.decayBound * Real.exp (-japaneseBracket v)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hg 2
        _ = S.decayBound ^ 2 * Real.exp (-2 * japaneseBracket v) := by
            rw [mul_pow, sq (Real.exp _), ← Real.exp_add]; congr 2; ring
    calc japaneseBracket v ^ γ * ‖gradient (S.w s) v‖ ^ 2
        ≤ japaneseBracket v ^ γ * (S.decayBound ^ 2 * Real.exp (-2 * japaneseBracket v)) :=
          mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg (japaneseBracket_nonneg v) γ)
      _ = S.decayBound ^ 2 * (japaneseBracket v ^ γ * Real.exp (-2 * japaneseBracket v)) := by ring
  have hΦ_cont : ContinuousOn Φ (Set.Icc 0 t) := by
    refine ContinuousOn.mono ?_ (Set.Icc_subset_Icc_right ht.2)
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_of_dominated
      (bound := fun v ↦
        S.decayBound ^ 2 * (japaneseBracket v ^ γ * Real.exp (-2 * japaneseBracket v)))
      (fun s ↦ (hΦ_int s.1 s.2).aestronglyMeasurable)
      (fun s ↦ Eventually.of_forall fun v ↦ by
        have hg := S.norm_gradient_le s.1 s.2 v
        simp only [sub_zero, neg_mul, one_mul] at hg
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
          (Real.rpow_nonneg (japaneseBracket_nonneg v) γ) (sq_nonneg _))]
        have hsq : ‖gradient (S.w s.1) v‖ ^ 2 ≤
            S.decayBound ^ 2 * Real.exp (-2 * japaneseBracket v) := by
          calc ‖gradient (S.w s.1) v‖ ^ 2 ≤ (S.decayBound * Real.exp (-japaneseBracket v)) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) hg 2
            _ = S.decayBound ^ 2 * Real.exp (-2 * japaneseBracket v) := by
                rw [mul_pow, sq (Real.exp _), ← Real.exp_add]; congr 2; ring
        calc japaneseBracket v ^ γ * ‖gradient (S.w s.1) v‖ ^ 2
            ≤ japaneseBracket v ^ γ * (S.decayBound ^ 2 * Real.exp (-2 * japaneseBracket v)) :=
              mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg (japaneseBracket_nonneg v) γ)
          _ = S.decayBound ^ 2 *
              (japaneseBracket v ^ γ * Real.exp (-2 * japaneseBracket v)) := by ring)
      (hint_exp2.const_mul (S.decayBound ^ 2))
      (Eventually.of_forall fun v ↦
        continuous_const.mul
          (((continuous_gradient_time S v).comp continuous_subtype_val).norm.pow 2))
  -- Step 1: for each h ∈ (0, 1] and j : Fin d, derive the integral inequality for E_{h, j}
  have hdiff_ineq : ∀ (h : ℝ), 0 < h → h ≤ 1 → ∀ (j : Fin d),
      let δ : EuclideanSpace ℝ (Fin d) := h • EuclideanSpace.single j (1 : ℝ)
      let E : ℝ → ℝ := fun s ↦ ∫ v, japaneseBracket v ^ γ * ((S.w s (v + δ) - S.w s v) / h) ^ 2
      ContinuousOn E (Set.Icc 0 t) ∧
      ∀ r ∈ Set.Icc 0 t, E r ≤ E 0 + ∫ σ in (0 : ℝ)..r, (C_a * E σ + C_b * Φ σ) := by
    intro h hh hh1 j δ E
    have hδ_norm : ‖δ‖ = h := by
      dsimp only [δ]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh, PiLp.norm_single, norm_one, mul_one]
    have hδ_le1 : ‖δ‖ ≤ 1 := hδ_norm.le.trans hh1
    obtain ⟨hE_cont_T1, hE_deriv⟩ :=
      diffQuot_energy_hasDerivAt_and_ibp S hLam_s hA_op_s hA_c1_s hγ hδ_le1 hh
    have hE_cont : ContinuousOn E (Set.Icc 0 t) :=
      hE_cont_T1.mono (Set.Icc_subset_Icc_right ht.2)
    refine ⟨hE_cont, fun r hr ↦ ?_⟩
    set G : ℝ → ℝ := fun s ↦ E s - ∫ σ in (0 : ℝ)..s, (C_a * E σ + C_b * Φ σ)
    have hI_cont : ContinuousOn (fun σ ↦ C_a * E σ + C_b * Φ σ) (Set.Icc 0 t) :=
      (continuousOn_const.mul hE_cont).add (continuousOn_const.mul hΦ_cont)
    have hG_cont : ContinuousOn G (Set.Icc 0 r) := by
      refine (hE_cont.mono (Set.Icc_subset_Icc_right hr.2)).sub ?_
      have hi_on : IntegrableOn (fun σ ↦ C_a * E σ + C_b * Φ σ) (Set.uIcc 0 r) volume := by
        rw [Set.uIcc_of_le hr.1]
        exact (hI_cont.mono (Set.Icc_subset_Icc_right hr.2)).integrableOn_Icc
      simpa only [Set.uIcc_of_le hr.1] using
        intervalIntegral.continuousOn_primitive_interval hi_on
    have hG_deriv : ∀ s ∈ Set.Ioo 0 r,
        HasDerivAt G (deriv E s - (C_a * E s + C_b * Φ s)) s ∧
        deriv E s ≤ C_a * E s + C_b * Φ s := by
      intro s hs
      have hs_t : s ∈ Set.Icc 0 t := ⟨hs.1.le, hs.2.le.trans hr.2⟩
      have hs_T1 : s ∈ Set.Ioo 0 T₁ := ⟨hs.1, (hs.2.trans_le hr.2).trans_le ht.2⟩
      have hs_cc : s ∈ Set.Icc 0 T₁ := ⟨hs_T1.1.le, hs_T1.2.le⟩
      have hdE := hE_deriv s hs_T1
      have hII : IntervalIntegrable (fun σ ↦ C_a * E σ + C_b * Φ σ) volume 0 s :=
        (hI_cont.mono (by
          rw [Set.uIcc_of_le hs.1.le]
          exact Set.Icc_subset_Icc_right (hs.2.le.trans hr.2))).intervalIntegrable
      have hsm : StronglyMeasurableAtFilter (fun σ ↦ C_a * E σ + C_b * Φ σ) (𝓝 s) volume := by
        rw [← nhdsWithin_eq_nhds.mpr (Icc_mem_nhds hs.1 (hs.2.trans_le hr.2))]
        exact ContinuousOn.stronglyMeasurableAtFilter_nhdsWithin hI_cont measurableSet_Icc s
      have hca : ContinuousAt (fun σ ↦ C_a * E σ + C_b * Φ σ) s :=
        hI_cont.continuousAt (Icc_mem_nhds hs.1 (hs.2.trans_le hr.2))
      have hdInt := intervalIntegral.integral_hasDerivAt_right hII hsm hca
      have hderiv_le : deriv E s ≤ C_a * E s + C_b * Φ s := by
        rw [hdE.deriv]
        set Δs : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦ (S.w s (v + δ) - S.w s v) / h
        set Qs : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
          fun v ↦ h⁻¹ • ((A (y s) (v + δ)).toEuclideanLin (gradient (S.w s) (v + δ)) -
            (A (y s) v).toEuclideanLin (gradient (S.w s) v))
        have hΔs_c1 : ContDiff ℝ 1 Δs :=
          ((((S.contDiff_two s hs_cc).of_le one_le_two).comp (contDiff_id.add contDiff_const)).sub
            ((S.contDiff_two s hs_cc).of_le one_le_two)).div_const h
        have hpw : ∀ v, -2 * inner ℝ (gradient (fun z ↦ japaneseBracket z ^ γ * Δs z) v) (Qs v) ≤
            C_a * (japaneseBracket v ^ γ * Δs v ^ 2) +
              C_b * (japaneseBracket v ^ γ * ‖gradient (S.w s) v‖ ^ 2) := fun v ↦ by
          have hfd_jb :=
            ((contDiff_one_japaneseBracket_rpow γ).differentiable one_ne_zero v).hasFDerivAt
          have hfd_Δ := (hΔs_c1.differentiable one_ne_zero v).hasFDerivAt
          have hgrad_prod : gradient (fun z ↦ japaneseBracket z ^ γ * Δs z) v =
              japaneseBracket v ^ γ • gradient Δs v +
                Δs v • gradient (fun z ↦ japaneseBracket z ^ γ) v := by
            apply (InnerProductSpace.toDual ℝ _).injective
            have hmul : HasFDerivAt (fun z ↦ japaneseBracket z ^ γ * Δs z)
                (japaneseBracket v ^ γ • fderiv ℝ Δs v +
                  Δs v • fderiv ℝ (fun z ↦ japaneseBracket z ^ γ) v) v := hfd_jb.mul hfd_Δ
            simp only [map_add, map_smul, toDual_gradient, hmul.fderiv]
          have hgrad_Δ : gradient Δs v = h⁻¹ • (gradient (S.w s) (v + δ) - gradient (S.w s) v) := by
            apply (InnerProductSpace.toDual ℝ _).injective
            have htr : HasFDerivAt (fun z ↦ S.w s (z + δ)) (fderiv ℝ (S.w s) (v + δ)) v := by
              have hc := ((S.contDiff_two s hs_cc).differentiable
                (by norm_num) (v + δ)).hasFDerivAt.comp v ((hasFDerivAt_id v).add_const δ)
              simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using hc
            have heq : Δs = fun z ↦ h⁻¹ * (S.w s (z + δ) - S.w s z) := funext fun z ↦ by
              dsimp only [Δs]; ring
            have hfd : HasFDerivAt Δs
                (h⁻¹ • (fderiv ℝ (S.w s) (v + δ) - fderiv ℝ (S.w s) v)) v := by
              rw [heq]
              exact (htr.sub
                ((S.contDiff_two s hs_cc).differentiable (by norm_num) v).hasFDerivAt).const_mul h⁻¹
            simp only [map_smul, map_sub, toDual_gradient, hfd.fderiv]
          have hQ_split : Qs v =
              (A (y s) (v + δ)).toEuclideanLin (gradient Δs v) +
                h⁻¹ • ((A (y s) (v + δ)).toEuclideanLin (gradient (S.w s) v) -
                  (A (y s) v).toEuclideanLin (gradient (S.w s) v)) := by
            rw [hgrad_Δ, map_smul, map_sub]
            dsimp only [Qs]
            rw [← smul_add, sub_add_sub_cancel]
          rw [hgrad_prod, hQ_split]
          have hysK : y s ∈ K := hyK s hs_t
          have hDAq : ‖h⁻¹ • ((A (y s) (v + δ)).toEuclideanLin (gradient (S.w s) v) -
                (A (y s) v).toEuclideanLin (gradient (S.w s) v))‖ ≤
              (d : ℝ) * C_A * ‖gradient (S.w s) v‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh)]
            have hlip := norm_sub_toEuclideanLin_le_of_fderiv_le hCA (hA_c1_s s hs_cc)
              (fun i j w ↦ (hA_derK i j (y s) hysK w).1) v δ (gradient (S.w s) v)
            rw [hδ_norm] at hlip
            calc h⁻¹ * ‖(A (y s) (v + δ)).toEuclideanLin (gradient (S.w s) v) -
                  (A (y s) v).toEuclideanLin (gradient (S.w s) v)‖
                ≤ h⁻¹ * ((d : ℝ) * C_A * h * ‖gradient (S.w s) v‖) :=
                  mul_le_mul_of_nonneg_left hlip (inv_pos.mpr hh).le
              _ = (d : ℝ) * C_A * ‖gradient (S.w s) v‖ := by field_simp [hh.ne']
          exact pointwise_young_gradient_bound hlam hLam.le hCA hγ
            (Real.rpow_nonneg (japaneseBracket_nonneg v) γ)
            (hellip (y s) hysK (v + δ) (gradient Δs v)).1
            (hA_opK (y s) hysK (v + δ) (gradient Δs v))
            hDAq (norm_gradient_japaneseBracket_rpow_le hγ v)
        have hE_int : Integrable (fun v ↦ japaneseBracket v ^ γ * Δs v ^ 2) volume := by
          set C₀ : ℝ := S.decayBound * (Real.exp 1 + 1) / h
          refine (hint_exp2.const_mul (C₀ ^ 2)).mono'
            (((continuous_japaneseBracket_rpow γ).mul (hΔs_c1.continuous.pow 2))
              |>.aestronglyMeasurable) (Eventually.of_forall fun v ↦ ?_)
          have h1 := S.abs_w_le s hs_cc (v + δ)
          have h2 := S.abs_w_le s hs_cc v
          simp only [sub_zero, neg_mul, one_mul] at h1 h2
          have hsh := exp_neg_japaneseBracket_shift_le hδ_le1 v
          have hΔv : |Δs v| ≤ C₀ * Real.exp (-japaneseBracket v) := by
            dsimp only [Δs, C₀]
            rw [abs_div, abs_of_pos hh, div_le_iff₀ hh]
            calc |S.w s (v + δ) - S.w s v| ≤ |S.w s (v + δ)| + |S.w s v| := abs_sub _ _
              _ ≤ S.decayBound * (Real.exp 1 * Real.exp (-japaneseBracket v)) +
                    S.decayBound * Real.exp (-japaneseBracket v) :=
                  add_le_add (h1.trans (mul_le_mul_of_nonneg_left hsh S.decayBound_nonneg)) h2
              _ = (S.decayBound * (Real.exp 1 + 1) / h) * Real.exp (-japaneseBracket v) * h := by
                  field_simp [hh.ne']
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
            (Real.rpow_nonneg (japaneseBracket_nonneg v) γ) (sq_nonneg _))]
          have hsq : Δs v ^ 2 ≤ C₀ ^ 2 * Real.exp (-2 * japaneseBracket v) := by
            calc Δs v ^ 2 = |Δs v| ^ 2 := (sq_abs _).symm
              _ ≤ (C₀ * Real.exp (-japaneseBracket v)) ^ 2 :=
                  pow_le_pow_left₀ (abs_nonneg _) hΔv 2
              _ = C₀ ^ 2 * Real.exp (-2 * japaneseBracket v) := by
                  rw [mul_pow, sq (Real.exp _), ← Real.exp_add]; congr 2; ring
          calc japaneseBracket v ^ γ * Δs v ^ 2
              ≤ japaneseBracket v ^ γ * (C₀ ^ 2 * Real.exp (-2 * japaneseBracket v)) :=
                mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg (japaneseBracket_nonneg v) γ)
            _ = C₀ ^ 2 * (japaneseBracket v ^ γ * Real.exp (-2 * japaneseBracket v)) := by ring
        have hlhs_int : Integrable (fun v ↦
            -2 * inner ℝ (gradient (fun z ↦ japaneseBracket z ^ γ * Δs z) v) (Qs v)) volume := by
          have hQ_c1 : ContDiff ℝ 1 Qs := by
            have hF_c1 := contDiff_one_toEuclideanLin_gradient (hA_c1_s s hs_cc)
              (S.contDiff_two s hs_cc)
            exact ((hF_c1.comp (contDiff_id.add contDiff_const)).sub hF_c1).const_smul h⁻¹
          have hψ_c1 : ContDiff ℝ 1 (fun z ↦ japaneseBracket z ^ γ * Δs z) :=
            (contDiff_one_japaneseBracket_rpow γ).mul hΔs_c1
          set C₀ : ℝ := S.decayBound * (Real.exp 1 + 1) / h
          have hC₀_nn : 0 ≤ C₀ := by dsimp only [C₀]; have := S.decayBound_nonneg; positivity
          refine (hint_exp2.const_mul (2 * (1 + γ) * Lam_s * C₀ ^ 2)).mono'
            ((continuous_const.mul
              (((InnerProductSpace.toDual ℝ _).symm.continuous.comp
                (hψ_c1.continuous_fderiv one_ne_zero)).inner hQ_c1.continuous))
              |>.aestronglyMeasurable)
            (Eventually.of_forall fun v ↦ ?_)
          have hsh := exp_neg_japaneseBracket_shift_le hδ_le1 v
          have hΔv : |Δs v| ≤ C₀ * Real.exp (-japaneseBracket v) := by
            have h1 := S.abs_w_le s hs_cc (v + δ)
            have h2 := S.abs_w_le s hs_cc v
            simp only [sub_zero, neg_mul, one_mul] at h1 h2
            dsimp only [Δs, C₀]; rw [abs_div, abs_of_pos hh, div_le_iff₀ hh]
            calc |S.w s (v + δ) - S.w s v| ≤ |S.w s (v + δ)| + |S.w s v| := abs_sub _ _
              _ ≤ S.decayBound * (Real.exp 1 * Real.exp (-japaneseBracket v)) +
                    S.decayBound * Real.exp (-japaneseBracket v) :=
                  add_le_add (h1.trans (mul_le_mul_of_nonneg_left hsh S.decayBound_nonneg)) h2
              _ = (S.decayBound * (Real.exp 1 + 1) / h) * Real.exp (-japaneseBracket v) * h := by
                  field_simp [hh.ne']
          have hgradΔv : ‖gradient Δs v‖ ≤ C₀ * Real.exp (-japaneseBracket v) := by
            have htr : HasFDerivAt (fun z ↦ S.w s (z + δ)) (fderiv ℝ (S.w s) (v + δ)) v := by
              have hc := ((S.contDiff_two s hs_cc).differentiable
                (by norm_num) (v + δ)).hasFDerivAt.comp v ((hasFDerivAt_id v).add_const δ)
              simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using hc
            have heq : Δs = fun z ↦ h⁻¹ * (S.w s (z + δ) - S.w s z) := funext fun z ↦ by
              dsimp only [Δs]; ring
            have hfd : HasFDerivAt Δs
                (h⁻¹ • (fderiv ℝ (S.w s) (v + δ) - fderiv ℝ (S.w s) v)) v := by
              rw [heq]
              exact (htr.sub
                ((S.contDiff_two s hs_cc).differentiable (by norm_num) v).hasFDerivAt).const_mul h⁻¹
            have hg1 := S.norm_gradient_le s hs_cc (v + δ)
            have hg2 := S.norm_gradient_le s hs_cc v
            simp only [sub_zero, neg_mul, one_mul] at hg1 hg2
            rw [← (InnerProductSpace.toDual ℝ _).norm_map, toDual_gradient] at hg1 hg2
            rw [← (InnerProductSpace.toDual ℝ _).norm_map, toDual_gradient, hfd.fderiv, norm_smul,
              Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh)]
            calc h⁻¹ * ‖fderiv ℝ (S.w s) (v + δ) - fderiv ℝ (S.w s) v‖
                ≤ h⁻¹ * (S.decayBound * (Real.exp 1 * Real.exp (-japaneseBracket v)) +
                    S.decayBound * Real.exp (-japaneseBracket v)) :=
                  mul_le_mul_of_nonneg_left
                    ((norm_sub_le _ _).trans (add_le_add
                      (hg1.trans (mul_le_mul_of_nonneg_left hsh S.decayBound_nonneg)) hg2))
                    (inv_pos.mpr hh).le
              _ = C₀ * Real.exp (-japaneseBracket v) := by dsimp only [C₀]; field_simp [hh.ne']
          have hQv : ‖Qs v‖ ≤ Lam_s * C₀ * Real.exp (-japaneseBracket v) := by
            have hg1 := S.norm_gradient_le s hs_cc (v + δ)
            have hg2 := S.norm_gradient_le s hs_cc v
            simp only [sub_zero, neg_mul, one_mul] at hg1 hg2
            dsimp only [Qs]
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh)]
            calc h⁻¹ * ‖(A (y s) (v + δ)).toEuclideanLin (gradient (S.w s) (v + δ)) -
                  (A (y s) v).toEuclideanLin (gradient (S.w s) v)‖
                ≤ h⁻¹ * (Lam_s * (S.decayBound * (Real.exp 1 * Real.exp (-japaneseBracket v))) +
                    Lam_s * (S.decayBound * Real.exp (-japaneseBracket v))) :=
                  mul_le_mul_of_nonneg_left
                    ((norm_sub_le _ _).trans (add_le_add
                      ((hA_op_s s hs_cc (v + δ) _).trans (mul_le_mul_of_nonneg_left
                        (hg1.trans (mul_le_mul_of_nonneg_left hsh S.decayBound_nonneg)) hLam_s.le))
                      ((hA_op_s s hs_cc v _).trans (mul_le_mul_of_nonneg_left hg2 hLam_s.le))))
                    (inv_pos.mpr hh).le
              _ = Lam_s * C₀ * Real.exp (-japaneseBracket v) := by
                  dsimp only [C₀]; field_simp [hh.ne']
          have hgrad_ψ : ‖gradient (fun z ↦ japaneseBracket z ^ γ * Δs z) v‖ ≤
              (1 + γ) * C₀ * (japaneseBracket v ^ γ * Real.exp (-japaneseBracket v)) := by
            have hfd_jb :=
              ((contDiff_one_japaneseBracket_rpow γ).differentiable one_ne_zero v).hasFDerivAt
            have hfd_Δ := (hΔs_c1.differentiable one_ne_zero v).hasFDerivAt
            have heq : gradient (fun z ↦ japaneseBracket z ^ γ * Δs z) v =
                japaneseBracket v ^ γ • gradient Δs v +
                  Δs v • gradient (fun z ↦ japaneseBracket z ^ γ) v := by
              apply (InnerProductSpace.toDual ℝ _).injective
              have hmul : HasFDerivAt (fun z ↦ japaneseBracket z ^ γ * Δs z)
                  (japaneseBracket v ^ γ • fderiv ℝ Δs v +
                    Δs v • fderiv ℝ (fun z ↦ japaneseBracket z ^ γ) v) v := hfd_jb.mul hfd_Δ
              simp only [map_add, map_smul, toDual_gradient, hmul.fderiv]
            rw [heq]
            calc ‖japaneseBracket v ^ γ • gradient Δs v +
                    Δs v • gradient (fun z ↦ japaneseBracket z ^ γ) v‖
                ≤ japaneseBracket v ^ γ * ‖gradient Δs v‖ +
                    |Δs v| * ‖gradient (fun z ↦ japaneseBracket z ^ γ) v‖ := by
                  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
                  · rw [norm_smul, Real.norm_eq_abs,
                      abs_of_nonneg (Real.rpow_nonneg (japaneseBracket_nonneg v) γ)]
                  · rw [norm_smul, Real.norm_eq_abs]
              _ ≤ japaneseBracket v ^ γ * (C₀ * Real.exp (-japaneseBracket v)) +
                    (C₀ * Real.exp (-japaneseBracket v)) * (γ * japaneseBracket v ^ γ) :=
                  add_le_add
                    (mul_le_mul_of_nonneg_left hgradΔv
                      (Real.rpow_nonneg (japaneseBracket_nonneg v) γ))
                    (mul_le_mul hΔv (norm_gradient_japaneseBracket_rpow_le hγ v)
                      (norm_nonneg _) (by positivity))
              _ = (1 + γ) * C₀ * (japaneseBracket v ^ γ * Real.exp (-japaneseBracket v)) := by ring
          have hjb_nn : 0 ≤ japaneseBracket v ^ γ := Real.rpow_nonneg (japaneseBracket_nonneg v) γ
          rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          calc 2 * |inner ℝ (gradient (fun z ↦ japaneseBracket z ^ γ * Δs z) v) (Qs v)|
              ≤ 2 * (((1 + γ) * C₀ * (japaneseBracket v ^ γ * Real.exp (-japaneseBracket v))) *
                  (Lam_s * C₀ * Real.exp (-japaneseBracket v))) :=
                mul_le_mul_of_nonneg_left
                  ((abs_real_inner_le_norm _ _).trans
                    (mul_le_mul hgrad_ψ hQv (norm_nonneg _) (by positivity))) (by norm_num)
            _ = 2 * (1 + γ) * Lam_s * C₀ ^ 2 *
                  (japaneseBracket v ^ γ * Real.exp (-2 * japaneseBracket v)) := by
                have hexp : Real.exp (-japaneseBracket v) * Real.exp (-japaneseBracket v) =
                    Real.exp (-2 * japaneseBracket v) := by
                  rw [← Real.exp_add]; congr 1; ring
                calc 2 * ((1 + γ) * C₀ * (japaneseBracket v ^ γ * Real.exp (-japaneseBracket v)) *
                      (Lam_s * C₀ * Real.exp (-japaneseBracket v)))
                    = 2 * (1 + γ) * Lam_s * C₀ ^ 2 * (japaneseBracket v ^ γ *
                        (Real.exp (-japaneseBracket v) * Real.exp (-japaneseBracket v))) := by ring
                  _ = _ := by rw [hexp]
        calc -2 * ∫ v, inner ℝ (gradient (fun z ↦ japaneseBracket z ^ γ * Δs z) v) (Qs v)
            = ∫ v, -2 * inner ℝ (gradient (fun z ↦ japaneseBracket z ^ γ * Δs z) v) (Qs v) :=
              (integral_const_mul _ _).symm
          _ ≤ ∫ v, (C_a * (japaneseBracket v ^ γ * Δs v ^ 2) +
                C_b * (japaneseBracket v ^ γ * ‖gradient (S.w s) v‖ ^ 2)) :=
              integral_mono hlhs_int
                ((hE_int.const_mul C_a).add ((hΦ_int s hs_cc).const_mul C_b)) hpw
          _ = C_a * E s + C_b * Φ s := by
              rw [integral_add (hE_int.const_mul C_a) ((hΦ_int s hs_cc).const_mul C_b),
                integral_const_mul, integral_const_mul]
      exact ⟨(hdE.sub hdInt).congr_deriv (by rw [hdE.deriv]), hderiv_le⟩
    have hanti : AntitoneOn G (Set.Icc 0 r) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 r) hG_cont ?_ ?_
      · intro s hs
        rw [interior_Icc] at hs
        exact (hG_deriv s hs).1.differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        rw [(hG_deriv s hs).1.deriv]
        linarith [(hG_deriv s hs).2]
    have hle := hanti (left_mem_Icc.mpr hr.1) (right_mem_Icc.mpr hr.1) hr.1
    dsimp only [G] at hle
    rw [intervalIntegral.integral_same, sub_zero] at hle
    linarith
  -- Step 2: sum over j : Fin d and send h_k = 1 / (k + 1) → 0⁺ via DCT
  set hseq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  set S_h : ℕ → ℝ → ℝ := fun k s ↦ ∑ j : Fin d,
    ∫ v, japaneseBracket v ^ γ *
      ((S.w s (v + hseq k • EuclideanSpace.single j (1 : ℝ)) - S.w s v) / hseq k) ^ 2
  have hS_cont : ∀ k, ContinuousOn (S_h k) (Set.Icc 0 t) := fun k ↦
    continuousOn_finsetSum _ fun j _ ↦
      (hdiff_ineq (hseq k) (by dsimp only [hseq]; positivity)
        (div_le_one_of_le₀ (by linarith) (by positivity)) j).1
  have hS_ineq : ∀ k, ∀ r ∈ Set.Icc 0 t,
      S_h k r ≤ S_h k 0 + ∫ σ in (0 : ℝ)..r, (C_a * S_h k σ + (d : ℝ) * C_b * Φ σ) := by
    intro k r hr
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin d))) fun j _ ↦
      (hdiff_ineq (hseq k) (by dsimp only [hseq]; positivity)
        (div_le_one_of_le₀ (by linarith) (by positivity)) j).2 r hr
    rw [Finset.sum_add_distrib] at hsum
    have hint_sum : ∑ j : Fin d, ∫ σ in (0 : ℝ)..r,
        (C_a * (∫ v, japaneseBracket v ^ γ *
          ((S.w σ (v + hseq k • EuclideanSpace.single j (1 : ℝ)) - S.w σ v) / hseq k) ^ 2) +
        C_b * Φ σ) =
        ∫ σ in (0 : ℝ)..r, (C_a * S_h k σ + (d : ℝ) * C_b * Φ σ) := by
      rw [← intervalIntegral.integral_finsetSum]
      · refine intervalIntegral.integral_congr fun σ _ ↦ ?_
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        dsimp only [S_h]; ring
      · intro j _
        have hEj := (hdiff_ineq (hseq k) (by dsimp only [hseq]; positivity)
          (div_le_one_of_le₀ (by linarith) (by positivity)) j).1
        exact (((continuousOn_const.mul hEj).add (continuousOn_const.mul hΦ_cont)).mono
          (by rw [Set.uIcc_of_le hr.1]; exact Set.Icc_subset_Icc_right hr.2)).intervalIntegrable
    rw [hint_sum] at hsum
    exact hsum
  -- Uniform MVT bound for difference quotients
  have hmvt_bd : ∀ k (j : Fin d), ∀ s ∈ Set.Icc 0 t, ∀ v,
      |(S.w s (v + hseq k • EuclideanSpace.single j (1 : ℝ)) - S.w s v) / hseq k| ≤
        (S.decayBound * Real.exp 1) * Real.exp (-japaneseBracket v) := by
    intro k j s hs v
    have hs_cc : s ∈ Set.Icc 0 T₁ := ⟨hs.1, hs.2.trans ht.2⟩
    set δ : EuclideanSpace ℝ (Fin d) := hseq k • EuclideanSpace.single j (1 : ℝ)
    have hh_pos : 0 < hseq k := by dsimp only [hseq]; positivity
    have hh_le1 : hseq k ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have hδ_norm : ‖δ‖ = hseq k := by
      dsimp only [δ]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh_pos, PiLp.norm_single, norm_one, mul_one]
    have hball : ∀ w ∈ Metric.closedBall v 1,
        ‖fderiv ℝ (S.w s) w‖ ≤ (S.decayBound * Real.exp 1) * Real.exp (-japaneseBracket v) := by
      intro w hw
      have hgw := S.norm_gradient_le s hs_cc w
      simp only [sub_zero, neg_mul, one_mul] at hgw
      rw [← (InnerProductSpace.toDual ℝ _).norm_map, toDual_gradient] at hgw
      have hdist : ‖w - v‖ ≤ 1 := by
        simpa only [Metric.mem_closedBall, dist_eq_norm] using hw
      have hsh := exp_neg_japaneseBracket_shift_le hdist v
      rw [add_sub_cancel] at hsh
      exact hgw.trans (by
        calc S.decayBound * Real.exp (-japaneseBracket w)
            ≤ S.decayBound * (Real.exp 1 * Real.exp (-japaneseBracket v)) :=
              mul_le_mul_of_nonneg_left hsh S.decayBound_nonneg
          _ = (S.decayBound * Real.exp 1) * Real.exp (-japaneseBracket v) := by ring)
    have hmvt := (convex_closedBall v 1).norm_image_sub_le_of_norm_fderiv_le
      (fun w _ ↦ (S.contDiff_two s hs_cc).differentiable (by norm_num) w)
      hball (Metric.mem_closedBall_self zero_le_one)
      (by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, hδ_norm]
        exact hh_le1)
    rw [Real.norm_eq_abs, add_sub_cancel_left, hδ_norm] at hmvt
    rw [abs_div, abs_of_pos hh_pos, div_le_iff₀ hh_pos]
    exact hmvt
  have hS_tend : ∀ s ∈ Set.Icc 0 t, Tendsto (fun k ↦ S_h k s) atTop (𝓝 (Φ s)) := by
    intro s hs
    have hs_cc : s ∈ Set.Icc 0 T₁ := ⟨hs.1, hs.2.trans ht.2⟩
    have hΦ_sum : Φ s = ∑ j : Fin d,
        ∫ v, japaneseBracket v ^ γ * (gradient (S.w s) v j) ^ 2 := by
      rw [← integral_finsetSum]
      · refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
        dsimp only
        rw [← Finset.mul_sum, EuclideanSpace.norm_sq_eq]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs]
      · intro j _
        refine (hΦ_int s hs_cc).mono'
          (((continuous_japaneseBracket_rpow γ).mul
            ((((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
              ((InnerProductSpace.toDual ℝ _).symm.continuous.comp
                ((S.contDiff_two s hs_cc).continuous_fderiv (by norm_num))))).pow 2))
            |>.aestronglyMeasurable) (Eventually.of_forall fun v ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
          (Real.rpow_nonneg (japaneseBracket_nonneg v) γ) (sq_nonneg _))]
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (japaneseBracket_nonneg v) γ)
        have hcoord : |gradient (S.w s) v j| ≤ ‖gradient (S.w s) v‖ :=
          PiLp.norm_apply_le (gradient (S.w s) v) j
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hcoord 2
    rw [hΦ_sum]
    refine tendsto_finsetSum _ fun j _ ↦ ?_
    refine tendsto_integral_of_dominated_convergence
      (bound := fun v ↦ (S.decayBound * Real.exp 1) ^ 2 *
        (japaneseBracket v ^ γ * Real.exp (-2 * japaneseBracket v)))
      (fun k ↦ ((continuous_japaneseBracket_rpow γ).mul
        (((((S.contDiff_two s hs_cc).continuous.comp (continuous_id.add continuous_const)).sub
          (S.contDiff_two s hs_cc).continuous).div_const (hseq k)).pow 2)).aestronglyMeasurable)
      (hint_exp2.const_mul ((S.decayBound * Real.exp 1) ^ 2))
      (fun k ↦ Eventually.of_forall fun v ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
          (Real.rpow_nonneg (japaneseBracket_nonneg v) γ) (sq_nonneg _))]
        have hsq : ((S.w s (v + hseq k • EuclideanSpace.single j (1 : ℝ)) - S.w s v) / hseq k) ^ 2 ≤
            (S.decayBound * Real.exp 1) ^ 2 * Real.exp (-2 * japaneseBracket v) := by
          calc _ = |(S.w s (v + hseq k • EuclideanSpace.single j (1 : ℝ)) - S.w s v) /
                hseq k| ^ 2 := (sq_abs _).symm
            _ ≤ ((S.decayBound * Real.exp 1) * Real.exp (-japaneseBracket v)) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) (hmvt_bd k j s hs v) 2
            _ = (S.decayBound * Real.exp 1) ^ 2 * Real.exp (-2 * japaneseBracket v) := by
                rw [mul_pow, sq (Real.exp _), ← Real.exp_add]; congr 2; ring
        calc japaneseBracket v ^ γ * _
            ≤ japaneseBracket v ^ γ *
                ((S.decayBound * Real.exp 1) ^ 2 * Real.exp (-2 * japaneseBracket v)) :=
              mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg (japaneseBracket_nonneg v) γ)
          _ = (S.decayBound * Real.exp 1) ^ 2 *
                (japaneseBracket v ^ γ * Real.exp (-2 * japaneseBracket v)) := by ring)
      (Eventually.of_forall fun v ↦ ?_)
    have hdiff_s : DifferentiableAt ℝ (S.w s) v :=
      (S.contDiff_two s hs_cc).differentiable (by norm_num) v
    have hline : HasDerivAt (fun r : ℝ ↦ S.w s (v + r • EuclideanSpace.single j (1 : ℝ)))
        (gradient (S.w s) v j) 0 := by
      have hray : HasDerivAt (fun r : ℝ ↦ v + r • EuclideanSpace.single j (1 : ℝ))
          (EuclideanSpace.single j (1 : ℝ)) 0 := by
        simpa only [one_smul] using
          ((hasDerivAt_id' (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add v
      have hdiff_s0 : HasFDerivAt (S.w s) (fderiv ℝ (S.w s) v)
          (v + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ)) := by
        simpa only [zero_smul, add_zero] using hdiff_s.hasFDerivAt
      have hcomp := hdiff_s0.comp_hasDerivAt (0 : ℝ) hray
      rw [← gradient_apply_eq_fderiv_single j] at hcomp
      exact hcomp
    have hslope := hline.tendsto_slope_zero_right
    have hh_tend : Tendsto hseq atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within hseq
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        (Eventually.of_forall fun k ↦ Set.mem_Ioi.mpr (by dsimp only [hseq]; positivity))
    have hdq : Tendsto (fun k ↦
        (S.w s (v + hseq k • EuclideanSpace.single j (1 : ℝ)) - S.w s v) / hseq k)
        atTop (𝓝 (gradient (S.w s) v j)) := by
      refine (hslope.comp hh_tend).congr fun k ↦ ?_
      simp only [Function.comp_def, zero_add, zero_smul, add_zero, smul_eq_mul, div_eq_inv_mul]
    exact tendsto_const_nhds.mul (hdq.pow 2)
  -- Uniform bound on S_h k σ for DCT in σ
  set B_S : ℝ := (d : ℝ) * (S.decayBound * Real.exp 1) ^ 2 *
    ∫ v : EuclideanSpace ℝ (Fin d), japaneseBracket v ^ γ * Real.exp (-2 * japaneseBracket v)
  have hS_bd : ∀ k, ∀ σ ∈ Set.Icc 0 t, |S_h k σ| ≤ B_S := fun k σ hσ ↦ by
    have hnn : 0 ≤ S_h k σ :=
      Finset.sum_nonneg fun j _ ↦ integral_nonneg fun v ↦
        mul_nonneg (Real.rpow_nonneg (japaneseBracket_nonneg v) γ) (sq_nonneg _)
    rw [abs_of_nonneg hnn]
    calc S_h k σ
        ≤ ∑ _j : Fin d, ∫ v, (S.decayBound * Real.exp 1) ^ 2 *
            (japaneseBracket v ^ γ * Real.exp (-2 * japaneseBracket v)) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          refine integral_mono_of_nonneg (Eventually.of_forall fun v ↦
            mul_nonneg (Real.rpow_nonneg (japaneseBracket_nonneg v) γ) (sq_nonneg _))
            (hint_exp2.const_mul _) (Eventually.of_forall fun v ↦ ?_)
          have hsq :
              ((S.w σ (v + hseq k • EuclideanSpace.single j (1 : ℝ)) - S.w σ v) / hseq k) ^ 2 ≤
              (S.decayBound * Real.exp 1) ^ 2 * Real.exp (-2 * japaneseBracket v) := by
            calc _ = |(S.w σ (v + hseq k • EuclideanSpace.single j (1 : ℝ)) - S.w σ v) /
                  hseq k| ^ 2 := (sq_abs _).symm
              _ ≤ ((S.decayBound * Real.exp 1) * Real.exp (-japaneseBracket v)) ^ 2 :=
                  pow_le_pow_left₀ (abs_nonneg _) (hmvt_bd k j σ hσ v) 2
              _ = (S.decayBound * Real.exp 1) ^ 2 * Real.exp (-2 * japaneseBracket v) := by
                  rw [mul_pow, sq (Real.exp _), ← Real.exp_add]; congr 2; ring
          calc japaneseBracket v ^ γ * _
              ≤ japaneseBracket v ^ γ *
                  ((S.decayBound * Real.exp 1) ^ 2 * Real.exp (-2 * japaneseBracket v)) :=
                mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg (japaneseBracket_nonneg v) γ)
            _ = (S.decayBound * Real.exp 1) ^ 2 *
                  (japaneseBracket v ^ γ * Real.exp (-2 * japaneseBracket v)) := by ring
      _ = B_S := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            integral_const_mul, B_S]
          ring
  have hΦ_gron : ∀ r ∈ Set.Icc 0 t, Φ r ≤ Φ 0 + C_K * ∫ σ in (0 : ℝ)..r, Φ σ := by
    intro r hr
    have hint_tend : Tendsto
        (fun k ↦ ∫ σ in (0 : ℝ)..r, (C_a * S_h k σ + (d : ℝ) * C_b * Φ σ))
        atTop (𝓝 (∫ σ in (0 : ℝ)..r, (C_a * Φ σ + (d : ℝ) * C_b * Φ σ))) := by
      have hsub_oc : Set.uIoc 0 r ⊆ Set.Icc 0 t := by
        rw [Set.uIoc_of_le hr.1]
        exact Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right hr.2)
      have hsub_cc : Set.uIcc 0 r ⊆ Set.Icc 0 t := by
        rw [Set.uIcc_of_le hr.1]; exact Set.Icc_subset_Icc_right hr.2
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (bound := fun σ ↦ C_a * B_S + (d : ℝ) * C_b * |Φ σ|)
        (Eventually.of_forall fun k ↦
          (((continuousOn_const.mul (hS_cont k)).add
            (continuousOn_const.mul hΦ_cont)).mono hsub_oc).aestronglyMeasurable
            measurableSet_uIoc)
        (Eventually.of_forall fun k ↦ Eventually.of_forall fun σ hσ ↦ by
          rw [Set.uIoc_of_le hr.1] at hσ
          have hσ_t : σ ∈ Set.Icc 0 t := ⟨hσ.1.le, hσ.2.trans hr.2⟩
          rw [Real.norm_eq_abs]
          calc |C_a * S_h k σ + (d : ℝ) * C_b * Φ σ|
              ≤ |C_a * S_h k σ| + |(d : ℝ) * C_b * Φ σ| := abs_add_le _ _
            _ = C_a * |S_h k σ| + (d : ℝ) * C_b * |Φ σ| := by
                rw [abs_mul, abs_mul, abs_of_nonneg hCa_nn,
                  abs_of_nonneg (mul_nonneg (Nat.cast_nonneg d) hCb_nn)]
            _ ≤ C_a * B_S + (d : ℝ) * C_b * |Φ σ| :=
                add_le_add (mul_le_mul_of_nonneg_left (hS_bd k σ hσ_t) hCa_nn) le_rfl)
        (((continuousOn_const.add
          (continuousOn_const.mul hΦ_cont.abs)).mono hsub_cc).intervalIntegrable)
        (Eventually.of_forall fun σ hσ ↦ by
          rw [Set.uIoc_of_le hr.1] at hσ
          exact (tendsto_const_nhds.mul (hS_tend σ ⟨hσ.1.le, hσ.2.trans hr.2⟩)).add
            tendsto_const_nhds)
    have hlim := le_of_tendsto_of_tendsto (hS_tend r hr)
      ((hS_tend 0 (left_mem_Icc.mpr ht.1)).add hint_tend)
      (Eventually.of_forall fun k ↦ hS_ineq k r hr)
    have hsimp : (∫ σ in (0 : ℝ)..r, (C_a * Φ σ + (d : ℝ) * C_b * Φ σ)) =
        C_K * ∫ σ in (0 : ℝ)..r, Φ σ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun σ _ ↦ ?_
      dsimp only [C_K]; ring
    linarith
  have hfinal := TauCeti.le_mul_exp_of_le_add_mul_integral hΦ_cont hCK_nn hΦ_gron t
    (right_mem_Icc.mpr ht.1)
  have hgw : S.w 0 = g := funext S.w_zero
  dsimp only [Φ] at hfinal
  rw [hgw, sub_zero] at hfinal
  linarith

end ClassicalGradientGronwall

end TauCeti.PDE
