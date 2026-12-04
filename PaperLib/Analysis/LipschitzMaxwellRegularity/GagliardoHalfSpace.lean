module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.Slobodeckij
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import TauCeti.Analysis.Sobolev.Trace.Hyperplane

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Half-Space Gagliardo $H^{1/2}$ Trace Inequality and $C^{1,1}$ Multiplier Stability

This module proves the elementary (under standard Lean axioms) Gagliardo hyperplane trace estimate
from
$H^1(\mathbb{R} \times \mathbb{R}^2)$ into $H^{1/2}(\mathbb{R}^2)$, bounded global Lipschitz
multiplier stability on $H^{1/2}(\mathbb{R}^2)$, the $C^{1,1}$ surface-normal weight Lipschitz
estimate, and the $C^{2,0} \Rightarrow C^{1,1}$ boundary regularity downgrade.

## Main declarations

* `MeasureTheory.HasCkHolderBoundary.one_one_of_two_zero`: uniform $C^{2,0}$ boundaries are
  uniformly $C^{1,1}$ with the same parameters.
* `MeasureTheory.normalWeight_bound_and_lipschitz`: for a $C^{1,1}$ graph profile $\phi$ with
  uniform $C^{1,1}$ bound $M$, the area-normalized directional weight
  $y' \mapsto (D\phi(y')(v') - v_n) / \sqrt{1 + \|D\phi(y')\|^2}$ is globally bounded and globally
  Lipschitz.
* `MeasureTheory.gagliardoHalfSpaceLintegral_hyperplaneTrace_le`: Gagliardo $H^{1/2}(\mathbb{R}^2)$
  seminorm control for `TauCeti.W1p.hyperplaneTrace` on $W^{1,2}(\mathbb{R} \times \mathbb{R}^2)$.
* `MeasureTheory.gagliardoHalfSpaceLintegral_mul_le`: stability of the $H^{1/2}(\mathbb{R}^2)$
  Gagliardo seminorm under multiplication by a globally bounded globally Lipschitz real function.
-/

public section

noncomputable section

namespace MeasureTheory

open Filter Metric Set TauCeti TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal NNReal

private abbrev Plane2 := EuclideanSpace ℝ (Fin 2)

/-! ### $C^{2,0} \Rightarrow C^{1,1}$ boundary regularity -/

/-- Every uniformly $C^{2,0}$ boundary is uniformly $C^{1,1}$ with the same parameters $r_0, M$. -/
theorem HasCkHolderBoundary.one_one_of_two_zero {n : ℕ} {r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (h : HasCkHolderBoundary 2 0 r₀ M Ω) :
    HasCkHolderBoundary 1 1 r₀ M Ω := by
  rcases hasCkHolderBoundary_iff.mp h with ⟨hn, _, _, _, hr₀, hM, hopen, hcharts⟩
  rw [hasCkHolderBoundary_iff]
  refine ⟨hn, le_rfl, zero_le_one, le_rfl, hr₀, hM, hopen, fun z hz ↦ ?_⟩
  obtain ⟨C, hcent, h0, hcd, hbd, _, hmatch⟩ := hcharts z hz
  have hd1 : ∀ x, DifferentiableAt ℝ (iteratedFDeriv ℝ 1 C.profile) x := fun x ↦
    (hcd.differentiable_iteratedFDeriv (m := 1) (by norm_num)).differentiableAt
  have hfd1 : ∀ x, ‖fderiv ℝ (iteratedFDeriv ℝ 1 C.profile) x‖ ≤ M := fun x ↦ by
    rw [norm_fderiv_iteratedFDeriv]
    exact hbd 2 le_rfl x
  refine ⟨C, hcent, h0, hcd.of_le (by norm_num), fun m hm x ↦ hbd m (by omega) x,
    fun _ a b ↦ ?_, hmatch⟩
  simpa only [Real.rpow_one] using
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun x _ ↦ hd1 x) (fun x _ ↦ hfd1 x)
      (mem_univ b) (mem_univ a)

/-! ### Global bound and Lipschitz constant for the $C^{1,1}$ normal-flux weight -/

/-- For a $C^{1,1}$ graph profile $\phi : \mathbb{R}^2 \to \mathbb{R}$ with uniform gradient and
Hessian-Lipschitz bound $M \ge 0$, the area-normalized directional weight
$y' \mapsto (D\phi(y')(v') - v_n) / \sqrt{1 + \|D\phi(y')\|^2}$ is globally bounded and globally
Lipschitz. -/
theorem normalWeight_bound_and_lipschitz {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hfd_bd : ∀ x : EuclideanSpace ℝ (Fin 2), ‖fderiv ℝ φ x‖ ≤ M)
    (hfd_lip : ∀ a b : EuclideanSpace ℝ (Fin 2), ‖fderiv ℝ φ a - fderiv ℝ φ b‖ ≤ M * ‖a - b‖)
    (v_n : ℝ) (v' : EuclideanSpace ℝ (Fin 2)) :
    let a : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun y' ↦ (fderiv ℝ φ y' v' - v_n) / Real.sqrt (1 + ‖fderiv ℝ φ y'‖ ^ 2)
    (∀ y', |a y'| ≤ M * ‖v'‖ + |v_n|) ∧
    (∀ x y, |a x - a y| ≤ (M * ‖v'‖ + (M * ‖v'‖ + |v_n|) * M) * ‖x - y‖) := by
  intro a
  let N : Plane2 → ℝ := fun y' ↦ fderiv ℝ φ y' v' - v_n
  let s : Plane2 → ℝ := fun y' ↦ Real.sqrt (1 + ‖fderiv ℝ φ y'‖ ^ 2)
  have hs_ge1 : ∀ y', 1 ≤ s y' := fun y' ↦ by
    dsimp only [s]
    have h1 : (1 : ℝ) ≤ 1 + ‖fderiv ℝ φ y'‖ ^ 2 := by nlinarith [norm_nonneg (fderiv ℝ φ y')]
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt h1
  have hs_pos : ∀ y', 0 < s y' := fun y' ↦ zero_lt_one.trans_le (hs_ge1 y')
  have hN_bd : ∀ y', |N y'| ≤ M * ‖v'‖ + |v_n| := fun y' ↦ by
    dsimp only [N]
    calc |fderiv ℝ φ y' v' - v_n|
        ≤ |fderiv ℝ φ y' v'| + |v_n| := abs_sub _ _
      _ = ‖fderiv ℝ φ y' v'‖ + |v_n| := by rw [Real.norm_eq_abs]
      _ ≤ ‖fderiv ℝ φ y'‖ * ‖v'‖ + |v_n| :=
          add_le_add ((fderiv ℝ φ y').le_opNorm v') le_rfl
      _ ≤ M * ‖v'‖ + |v_n| :=
          add_le_add (mul_le_mul_of_nonneg_right (hfd_bd y') (norm_nonneg _)) le_rfl
  have hN_lip : ∀ x y, |N x - N y| ≤ M * ‖v'‖ * ‖x - y‖ := fun x y ↦ by
    have hsub : N x - N y = (fderiv ℝ φ x - fderiv ℝ φ y) v' := by simp [N]
    rw [hsub, ← Real.norm_eq_abs]
    calc ‖(fderiv ℝ φ x - fderiv ℝ φ y) v'‖
        ≤ ‖fderiv ℝ φ x - fderiv ℝ φ y‖ * ‖v'‖ := (fderiv ℝ φ x - fderiv ℝ φ y).le_opNorm v'
      _ ≤ (M * ‖x - y‖) * ‖v'‖ := mul_le_mul_of_nonneg_right (hfd_lip x y) (norm_nonneg _)
      _ = M * ‖v'‖ * ‖x - y‖ := by ring
  have hs_lip : ∀ x y, |s x - s y| ≤ M * ‖x - y‖ := fun x y ↦ by
    have hsum_pos : 0 < s x + s y := add_pos (hs_pos x) (hs_pos y)
    have hnf_le_s : ∀ z, ‖fderiv ℝ φ z‖ ≤ s z := fun z ↦
      Real.le_sqrt_of_sq_le (by linarith)
    have hsq : s x ^ 2 - s y ^ 2 = ‖fderiv ℝ φ x‖ ^ 2 - ‖fderiv ℝ φ y‖ ^ 2 := by
      dsimp only [s]
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      ring
    have hprod : |s x - s y| * (s x + s y) =
        |‖fderiv ℝ φ x‖ - ‖fderiv ℝ φ y‖| * (‖fderiv ℝ φ x‖ + ‖fderiv ℝ φ y‖) := by
      rw [← abs_of_pos hsum_pos, ← abs_mul,
        show (s x - s y) * (s x + s y) = s x ^ 2 - s y ^ 2 by ring, hsq,
        show ‖fderiv ℝ φ x‖ ^ 2 - ‖fderiv ℝ φ y‖ ^ 2 =
          (‖fderiv ℝ φ x‖ - ‖fderiv ℝ φ y‖) * (‖fderiv ℝ φ x‖ + ‖fderiv ℝ φ y‖) by ring,
        abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    have hfrac : |s x - s y| ≤ |‖fderiv ℝ φ x‖ - ‖fderiv ℝ φ y‖| := by
      have hle : |s x - s y| * (s x + s y) ≤
          |‖fderiv ℝ φ x‖ - ‖fderiv ℝ φ y‖| * (s x + s y) := by
        rw [hprod]
        exact mul_le_mul_of_nonneg_left (add_le_add (hnf_le_s x) (hnf_le_s y)) (abs_nonneg _)
      exact le_of_mul_le_mul_right hle hsum_pos
    exact hfrac.trans ((abs_norm_sub_norm_le _ _).trans (hfd_lip x y))
  refine ⟨fun y' ↦ ?_, fun x y ↦ ?_⟩
  · dsimp only [a]
    rw [abs_div, abs_of_pos (hs_pos y')]
    exact (div_le_self (abs_nonneg _) (hs_ge1 y')).trans (hN_bd y')
  · have hdiff : a x - a y =
        ((N x - N y) * s y + N y * (s y - s x)) / (s x * s y) := by
      dsimp only [a, N, s]
      have hx : Real.sqrt (1 + ‖fderiv ℝ φ x‖ ^ 2) ≠ 0 := (hs_pos x).ne'
      have hy : Real.sqrt (1 + ‖fderiv ℝ φ y‖ ^ 2) ≠ 0 := (hs_pos y).ne'
      field_simp [hx, hy]
      ring
    rw [hdiff, abs_div, abs_of_pos (mul_pos (hs_pos x) (hs_pos y))]
    have hden_ge_sy : s y ≤ s x * s y := le_mul_of_one_le_left (hs_pos y).le (hs_ge1 x)
    have hden_ge1 : 1 ≤ s x * s y := one_le_mul_of_one_le_of_one_le (hs_ge1 x) (hs_ge1 y)
    calc |(N x - N y) * s y + N y * (s y - s x)| / (s x * s y)
        ≤ (|(N x - N y) * s y| + |N y * (s y - s x)|) / (s x * s y) := by
          gcongr; exact abs_add_le _ _
      _ = |N x - N y| / s x + |N y| * |s x - s y| / (s x * s y) := by
          rw [add_div, abs_mul, abs_mul, abs_of_pos (hs_pos y), abs_sub_comm (s y) (s x),
            mul_div_mul_right _ _ (hs_pos y).ne']
      _ ≤ |N x - N y| + |N y| * |s x - s y| :=
          add_le_add (div_le_self (abs_nonneg _) (hs_ge1 x))
            (div_le_self (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hden_ge1)
      _ ≤ M * ‖v'‖ * ‖x - y‖ + (M * ‖v'‖ + |v_n|) * (M * ‖x - y‖) :=
          add_le_add (hN_lip x y)
            (mul_le_mul (hN_bd y) (hs_lip x y) (abs_nonneg _) (by positivity))
      _ = (M * ‖v'‖ + (M * ‖v'‖ + |v_n|) * M) * ‖x - y‖ := by ring

/-! ### Elementary one-dimensional weighted Cauchy--Schwarz inequalities -/

private lemma sq_integral_Ioo_le_weighted {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_nn : ∀ s, 0 ≤ g s) {r : ℝ} (hr : 0 < r) :
    (∫ s in Ioo 0 r, g s) ^ 2 ≤
      2 * r ^ (1 / 2 : ℝ) * ∫ s in Ioo 0 r, s ^ (1 / 2 : ℝ) * g s ^ 2 := by
  have hint_g : IntegrableOn g (Ioo 0 r) volume :=
    (hg_cont.continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hint_rhs : IntegrableOn (fun s ↦ s ^ (1 / 2 : ℝ) * g s ^ 2) (Ioo 0 r) volume := by
    have hcont : ContinuousOn (fun s : ℝ ↦ s ^ (1 / 2 : ℝ) * g s ^ 2) (Icc 0 r) :=
      (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr (by norm_num)).mul
        (hg_cont.pow 2).continuousOn
    exact hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hint_inv : IntegrableOn (fun s : ℝ ↦ s ^ (-1 / 2 : ℝ)) (Ioo 0 r) volume := by
    have hi : IntervalIntegrable (fun s : ℝ ↦ s ^ (-1 / 2 : ℝ)) volume 0 r :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hr.le).mp hi
  have hval_inv : ∫ s in Ioo 0 r, s ^ (-1 / 2 : ℝ) = 2 * r ^ (1 / 2 : ℝ) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le,
      integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -1 / 2))]
    have hzero : (0 : ℝ) ^ ((-1 / 2 : ℝ) + 1) = 0 := by
      rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]
      exact Real.zero_rpow (by norm_num)
    rw [hzero, sub_zero, show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]
    ring
  set A : ℝ := ∫ s in Ioo 0 r, g s
  set B : ℝ := ∫ s in Ioo 0 r, s ^ (1 / 2 : ℝ) * g s ^ 2
  have hA_nn : 0 ≤ A := setIntegral_nonneg measurableSet_Ioo fun s _ ↦ hg_nn s
  have hB_nn : 0 ≤ B := setIntegral_nonneg measurableSet_Ioo fun s hs ↦
    mul_nonneg (Real.rpow_nonneg hs.1.le _) (sq_nonneg _)
  have hlam : ∀ lam : ℝ, 0 < lam → A ≤ lam * r ^ (1 / 2 : ℝ) + B / (2 * lam) := by
    intro lam hlam_pos
    have hpt : ∀ s ∈ Ioo 0 r,
        g s ≤ (lam / 2) * s ^ (-1 / 2 : ℝ) + (1 / (2 * lam)) * (s ^ (1 / 2 : ℝ) * g s ^ 2) := by
      intro s hs
      have hs_pos : 0 < s := hs.1
      have hmul : s ^ (-1 / 2 : ℝ) * s ^ (1 / 2 : ℝ) = 1 := by
        rw [← Real.rpow_add hs_pos, show (-1 / 2 : ℝ) + 1 / 2 = 0 by norm_num, Real.rpow_zero]
      have hsq : 0 ≤ (Real.sqrt lam * s ^ (-1 / 4 : ℝ) -
          (1 / Real.sqrt lam) * s ^ (1 / 4 : ℝ) * g s) ^ 2 := sq_nonneg _
      have hs1 : (s ^ (-1 / 4 : ℝ)) ^ 2 = s ^ (-1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hs_pos.le]; norm_num
      have hs2 : (s ^ (1 / 4 : ℝ)) ^ 2 = s ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hs_pos.le]; norm_num
      have hs12 : s ^ (-1 / 4 : ℝ) * s ^ (1 / 4 : ℝ) = 1 := by
        rw [← Real.rpow_add hs_pos, show (-1 / 4 : ℝ) + 1 / 4 = 0 by norm_num, Real.rpow_zero]
      have hsqrt_ne : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam_pos).ne'
      have hsq_lam : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam_pos.le
      have hexp : (Real.sqrt lam * s ^ (-1 / 4 : ℝ) -
          (1 / Real.sqrt lam) * s ^ (1 / 4 : ℝ) * g s) ^ 2 =
          lam * s ^ (-1 / 2 : ℝ) + (1 / lam) * (s ^ (1 / 2 : ℝ) * g s ^ 2) - 2 * g s := by
        calc (Real.sqrt lam * s ^ (-1 / 4 : ℝ) -
              (1 / Real.sqrt lam) * s ^ (1 / 4 : ℝ) * g s) ^ 2
            = (Real.sqrt lam ^ 2) * (s ^ (-1 / 4 : ℝ)) ^ 2 +
              (1 / Real.sqrt lam ^ 2) * ((s ^ (1 / 4 : ℝ)) ^ 2 * g s ^ 2) -
              2 * ((Real.sqrt lam * (1 / Real.sqrt lam)) *
                (s ^ (-1 / 4 : ℝ) * s ^ (1 / 4 : ℝ))) * g s := by ring
          _ = lam * s ^ (-1 / 2 : ℝ) + (1 / lam) * (s ^ (1 / 2 : ℝ) * g s ^ 2) - 2 * g s := by
              rw [hsq_lam, hs1, hs2, hs12, mul_one_div_cancel hsqrt_ne, mul_one, mul_one]
      rw [hexp] at hsq
      have hhalf : (lam / 2) * s ^ (-1 / 2 : ℝ) +
            (1 / (2 * lam)) * (s ^ (1 / 2 : ℝ) * g s ^ 2) - g s =
          (lam * s ^ (-1 / 2 : ℝ) + (1 / lam) * (s ^ (1 / 2 : ℝ) * g s ^ 2) - 2 * g s) / 2 := by
        ring
      linarith
    have hint_comb : IntegrableOn
        (fun s ↦ (lam / 2) * s ^ (-1 / 2 : ℝ) + (1 / (2 * lam)) * (s ^ (1 / 2 : ℝ) * g s ^ 2))
        (Ioo 0 r) volume :=
      (hint_inv.const_mul _).add (hint_rhs.const_mul _)
    calc A ≤ ∫ s in Ioo 0 r,
            ((lam / 2) * s ^ (-1 / 2 : ℝ) + (1 / (2 * lam)) * (s ^ (1 / 2 : ℝ) * g s ^ 2)) :=
          setIntegral_mono_on hint_g hint_comb measurableSet_Ioo hpt
      _ = (lam / 2) * (∫ s in Ioo 0 r, s ^ (-1 / 2 : ℝ)) +
            (1 / (2 * lam)) * B := by
          rw [integral_add (hint_inv.const_mul _) (hint_rhs.const_mul _),
            integral_const_mul, integral_const_mul]
      _ = lam * r ^ (1 / 2 : ℝ) + B / (2 * lam) := by rw [hval_inv]; ring
  rcases hB_nn.eq_or_lt with hB0 | hBpos
  · have hA0 : A ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hrp : 0 < r ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hr _
      have h := hlam (ε / r ^ (1 / 2 : ℝ)) (div_pos hε hrp)
      rw [← hB0, zero_div, add_zero, div_mul_cancel₀ _ hrp.ne'] at h
      linarith
    have hAeq : A = 0 := le_antisymm hA0 hA_nn
    rw [hAeq, ← hB0]; norm_num
  · have hrp : 0 < r ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hr _
    set lam : ℝ := Real.sqrt (B / (2 * r ^ (1 / 2 : ℝ)))
    have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (by positivity)
    have hlam_sq : lam ^ 2 = B / (2 * r ^ (1 / 2 : ℝ)) := Real.sq_sqrt (by positivity)
    have h := hlam lam hlam_pos
    have hkey : lam * r ^ (1 / 2 : ℝ) + B / (2 * lam) = Real.sqrt (2 * r ^ (1 / 2 : ℝ) * B) := by
      have h1 : lam * r ^ (1 / 2 : ℝ) = Real.sqrt (2 * r ^ (1 / 2 : ℝ) * B) / 2 := by
        rw [← sq_eq_sq₀ (by positivity) (by positivity), mul_pow, div_pow, hlam_sq,
          Real.sq_sqrt (by positivity)]
        field_simp [hrp.ne']
      have h2 : B / (2 * lam) = Real.sqrt (2 * r ^ (1 / 2 : ℝ) * B) / 2 := by
        rw [← sq_eq_sq₀ (by positivity) (by positivity), div_pow, div_pow, mul_pow, hlam_sq,
          Real.sq_sqrt (by positivity)]
        field_simp [hrp.ne', hBpos.ne']
      linarith
    rw [hkey] at h
    calc A ^ 2 ≤ (Real.sqrt (2 * r ^ (1 / 2 : ℝ) * B)) ^ 2 := pow_le_pow_left₀ hA_nn h 2
      _ = 2 * r ^ (1 / 2 : ℝ) * B := Real.sq_sqrt (by positivity)

private lemma sq_integral_Ioo_unit_le {g : ℝ → ℝ} (hg_cont : Continuous g) :
    (∫ s in Ioo (0 : ℝ) 1, g s) ^ 2 ≤ ∫ s in Ioo (0 : ℝ) 1, g s ^ 2 := by
  have hint1 : IntegrableOn g (Ioo (0 : ℝ) 1) volume :=
    hg_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hint2 : IntegrableOn (fun s ↦ g s ^ 2) (Ioo (0 : ℝ) 1) volume :=
    (hg_cont.pow 2).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  set c : ℝ := ∫ s in Ioo (0 : ℝ) 1, g s
  have hnn : 0 ≤ ∫ s in Ioo (0 : ℝ) 1, (g s - c) ^ 2 :=
    setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
  have hexp : (fun s ↦ (g s - c) ^ 2) = fun s ↦ (g s ^ 2 - (2 * c) * g s) + c ^ 2 := by
    ext s; ring
  have hconst : IntegrableOn (fun _ : ℝ ↦ c ^ 2) (Ioo (0 : ℝ) 1) volume :=
    integrableOn_const (by rw [Real.volume_Ioo]; simp)
  have hsub_int : IntegrableOn (fun s ↦ g s ^ 2 - (2 * c) * g s) (Ioo (0 : ℝ) 1) volume :=
    hint2.sub (hint1.const_mul (2 * c))
  rw [hexp, integral_add hsub_int hconst,
    integral_sub hint2 (hint1.const_mul (2 * c)), integral_const_mul, setIntegral_const,
    Measure.real_def, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one,
    smul_eq_mul, one_mul] at hnn
  linarith

/-! ### Smooth half-space Gagliardo trace inequality -/

private def planeHalfSeminormLint (g : Plane2 → ℝ) : ℝ≥0∞ :=
  ∫⁻ z : Plane2 × Plane2,
    ENNReal.ofReal (|g z.1 - g z.2| ^ 2 / ‖z.1 - z.2‖ ^ 3) ∂(volume.prod volume)

private lemma planeHalfSeminormLint_eq_gagliardoSeminorm_sq (g : Plane2 → ℝ) :
    planeHalfSeminormLint g = (gagliardoSeminorm 2 (1 / 2) 2 univ volume g) ^ (2 : ℝ) := by
  rw [gagliardoSeminorm_apply, Measure.restrict_univ, eLpNorm'_eq_lintegral_eNorm,
    ← ENNReal.rpow_mul, one_div_mul_cancel two_ne_zero, ENNReal.rpow_one]
  refine lintegral_congr fun z ↦ ?_
  simp only [gagliardoDiffQuotient_apply, Real.eNorm_eq_ofReal_abs]
  rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
  congr 1
  rw [show (((2 : ℕ) : ℝ) + 1 / 2 * 2) / 2 = 3 / 2 by norm_num, abs_div,
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), Real.rpow_two, div_pow,
    ← Real.rpow_natCast (‖z.1 - z.2‖ ^ (3 / 2 : ℝ)) 2,
    ← Real.rpow_mul (norm_nonneg _)]
  norm_num

private lemma ofReal_sq_sub_vertical_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ))
    (x : E) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (|φ (WithLp.toLp 2 (r, x)) - φ (WithLp.toLp 2 (0, x))| ^ 2) ≤
      ENNReal.ofReal (2 * r ^ (1 / 2 : ℝ)) *
        ∫⁻ s in Ioo 0 r,
          ENNReal.ofReal (s ^ (1 / 2 : ℝ) * ‖fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ)
            (WithLp.toLp 2 (s, x))‖ ^ 2) := by
  let path : ℝ → WithLp 2 (ℝ × E) := fun s ↦ WithLp.toLp 2 (s, x)
  have hpath_cd : ContDiff ℝ 1 path :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.contDiff).comp
      (contDiff_id.prodMk contDiff_const)
  have hφ_cd : ContDiff ℝ 1 (φ : WithLp 2 (ℝ × E) → ℝ) := φ.contDiff.of_le (by simp)
  have hderiv : ∀ s : ℝ, HasDerivAt (fun t ↦ φ (path t))
      (fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) (path s) (WithLp.toLp 2 (1, (0 : E)))) s := by
    intro s
    have hp : HasDerivAt path (WithLp.toLp 2 (1, (0 : E))) s :=
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.hasFDerivAt).comp_hasDerivAt s
        ((hasDerivAt_id s).prodMk (hasDerivAt_const s x))
    exact (hφ_cd.differentiable one_ne_zero (path s)).hasFDerivAt.comp_hasDerivAt s hp
  have hcont_d : Continuous (fun s : ℝ ↦
      fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) (path s) (WithLp.toLp 2 (1, (0 : E)))) :=
    ((hφ_cd.continuous_fderiv one_ne_zero).comp hpath_cd.continuous).clm_apply continuous_const
  have hftc : ∫ s in (0 : ℝ)..r,
      fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) (path s) (WithLp.toLp 2 (1, (0 : E))) =
      φ (path r) - φ (path 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
      (hcont_d.intervalIntegrable 0 r)
  let G : ℝ → ℝ := fun s ↦ ‖fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) (path s)‖
  have hG_cont : Continuous G :=
    ((hφ_cd.continuous_fderiv one_ne_zero).comp hpath_cd.continuous).norm
  have habs_le : |φ (path r) - φ (path 0)| ≤ ∫ s in Ioo 0 r, G s := by
    rw [← hftc, intervalIntegral.integral_of_le hr.le, integral_Ioc_eq_integral_Ioo]
    calc |∫ s in Ioo 0 r,
            fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) (path s) (WithLp.toLp 2 (1, (0 : E)))|
        ≤ ∫ s in Ioo 0 r,
            |fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) (path s) (WithLp.toLp 2 (1, (0 : E)))| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ s in Ioo 0 r, G s := by
          refine setIntegral_mono_on (hcont_d.abs.continuousOn.integrableOn_Icc.mono_set
            Ioo_subset_Icc_self) (hG_cont.continuousOn.integrableOn_Icc.mono_set
            Ioo_subset_Icc_self) measurableSet_Ioo fun s _ ↦ ?_
          have hb := (fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) (path s)).le_opNorm
            (WithLp.toLp 2 (1, (0 : E)))
          simpa [G, Real.norm_eq_abs, WithLp.norm_toLp_fst] using hb
  have hsq_le : |φ (path r) - φ (path 0)| ^ 2 ≤
      2 * r ^ (1 / 2 : ℝ) * ∫ s in Ioo 0 r, s ^ (1 / 2 : ℝ) * G s ^ 2 :=
    (pow_le_pow_left₀ (abs_nonneg _) habs_le 2).trans
      (sq_integral_Ioo_le_weighted hG_cont (fun s ↦ norm_nonneg _) hr)
  have hint_rhs : IntegrableOn (fun s ↦ s ^ (1 / 2 : ℝ) * G s ^ 2) (Ioo 0 r) volume := by
    have hc : ContinuousOn (fun s : ℝ ↦ s ^ (1 / 2 : ℝ) * G s ^ 2) (Icc 0 r) :=
      (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr (by norm_num)).mul
        (hG_cont.pow 2).continuousOn
    exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  calc ENNReal.ofReal (|φ (path r) - φ (path 0)| ^ 2)
      ≤ ENNReal.ofReal (2 * r ^ (1 / 2 : ℝ) * ∫ s in Ioo 0 r, s ^ (1 / 2 : ℝ) * G s ^ 2) :=
        ENNReal.ofReal_le_ofReal hsq_le
    _ = ENNReal.ofReal (2 * r ^ (1 / 2 : ℝ)) *
          ENNReal.ofReal (∫ s in Ioo 0 r, s ^ (1 / 2 : ℝ) * G s ^ 2) :=
        ENNReal.ofReal_mul (by positivity)
    _ = ENNReal.ofReal (2 * r ^ (1 / 2 : ℝ)) *
          ∫⁻ s in Ioo 0 r, ENNReal.ofReal (s ^ (1 / 2 : ℝ) * G s ^ 2) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint_rhs
          ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦
            mul_nonneg (Real.rpow_nonneg hs.1.le _) (sq_nonneg _))]

private lemma ofReal_sq_sub_horizontal_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ))
    (y h : E) (r : ℝ) :
    ENNReal.ofReal (|φ (WithLp.toLp 2 (r, y + h)) - φ (WithLp.toLp 2 (r, y))| ^ 2) ≤
      ENNReal.ofReal (‖h‖ ^ 2) *
        ∫⁻ t in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (‖fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ)
            (WithLp.toLp 2 (r, y + t • h))‖ ^ 2) := by
  let path : ℝ → WithLp 2 (ℝ × E) := fun t ↦ WithLp.toLp 2 (r, y + t • h)
  have hpath_cd : ContDiff ℝ 1 path :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.contDiff).comp
      (contDiff_const.prodMk (contDiff_const.add (contDiff_id.smul contDiff_const)))
  have hφ_cd : ContDiff ℝ 1 (φ : WithLp 2 (ℝ × E) → ℝ) := φ.contDiff.of_le (by simp)
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s ↦ φ (path s))
      (fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) (path t) (WithLp.toLp 2 ((0 : ℝ), h))) t := by
    intro t
    have hsm : HasDerivAt (fun s : ℝ ↦ y + s • h) h t := by
      simpa using (hasDerivAt_id t |>.smul_const h).const_add y
    have hp : HasDerivAt path (WithLp.toLp 2 ((0 : ℝ), h)) t :=
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.hasFDerivAt).comp_hasDerivAt t
        ((hasDerivAt_const t r).prodMk hsm)
    exact (hφ_cd.differentiable one_ne_zero (path t)).hasFDerivAt.comp_hasDerivAt t hp
  have hcont_d : Continuous (fun t : ℝ ↦
      fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) (path t) (WithLp.toLp 2 ((0 : ℝ), h))) :=
    ((hφ_cd.continuous_fderiv one_ne_zero).comp hpath_cd.continuous).clm_apply continuous_const
  have hftc : ∫ t in (0 : ℝ)..1,
      fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) (path t) (WithLp.toLp 2 ((0 : ℝ), h)) =
      φ (WithLp.toLp 2 (r, y + h)) - φ (WithLp.toLp 2 (r, y)) := by
    simpa [path] using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hderiv t) (hcont_d.intervalIntegrable 0 1)
  let G : ℝ → ℝ := fun t ↦ ‖fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) (path t)‖
  have hG_cont : Continuous G :=
    ((hφ_cd.continuous_fderiv one_ne_zero).comp hpath_cd.continuous).norm
  have habs_le : |φ (WithLp.toLp 2 (r, y + h)) - φ (WithLp.toLp 2 (r, y))| ≤
      ‖h‖ * ∫ t in Ioo (0 : ℝ) 1, G t := by
    rw [← hftc, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul]
    calc |∫ t in Ioo (0 : ℝ) 1,
            fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) (path t) (WithLp.toLp 2 ((0 : ℝ), h))|
        ≤ ∫ t in Ioo (0 : ℝ) 1,
            |fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) (path t) (WithLp.toLp 2 ((0 : ℝ), h))| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ t in Ioo (0 : ℝ) 1, ‖h‖ * G t := by
          refine setIntegral_mono_on
            (hcont_d.abs.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
            ((continuous_const.mul hG_cont).continuousOn.integrableOn_Icc.mono_set
              Ioo_subset_Icc_self)
            measurableSet_Ioo fun t _ ↦ ?_
          have hb := (fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) (path t)).le_opNorm
            (WithLp.toLp 2 ((0 : ℝ), h))
          simpa [G, Real.norm_eq_abs, WithLp.norm_toLp_snd, mul_comm] using hb
  have hsq_le : |φ (WithLp.toLp 2 (r, y + h)) - φ (WithLp.toLp 2 (r, y))| ^ 2 ≤
      ‖h‖ ^ 2 * ∫ t in Ioo (0 : ℝ) 1, G t ^ 2 := by
    calc |φ (WithLp.toLp 2 (r, y + h)) - φ (WithLp.toLp 2 (r, y))| ^ 2
        ≤ (‖h‖ * ∫ t in Ioo (0 : ℝ) 1, G t) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs_le 2
      _ = ‖h‖ ^ 2 * (∫ t in Ioo (0 : ℝ) 1, G t) ^ 2 := mul_pow _ _ 2
      _ ≤ ‖h‖ ^ 2 * ∫ t in Ioo (0 : ℝ) 1, G t ^ 2 :=
          mul_le_mul_of_nonneg_left (sq_integral_Ioo_unit_le hG_cont) (sq_nonneg _)
  have hint_rhs : IntegrableOn (fun t ↦ G t ^ 2) (Ioo (0 : ℝ) 1) volume :=
    (hG_cont.pow 2).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  calc ENNReal.ofReal (|φ (WithLp.toLp 2 (r, y + h)) - φ (WithLp.toLp 2 (r, y))| ^ 2)
      ≤ ENNReal.ofReal (‖h‖ ^ 2 * ∫ t in Ioo (0 : ℝ) 1, G t ^ 2) :=
        ENNReal.ofReal_le_ofReal hsq_le
    _ = ENNReal.ofReal (‖h‖ ^ 2) * ENNReal.ofReal (∫ t in Ioo (0 : ℝ) 1, G t ^ 2) :=
        ENNReal.ofReal_mul (sq_nonneg _)
    _ = ENNReal.ofReal (‖h‖ ^ 2) * ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (G t ^ 2) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint_rhs (Eventually.of_forall fun _ ↦ sq_nonneg _)]

private def planeSphereMeasure : ℝ≥0∞ :=
  (volume : Measure Plane2).toSphere univ

private lemma planeSphereMeasure_lt_top : planeSphereMeasure < ⊤ :=
  measure_lt_top _ _

private lemma lintegral_Ioi_rpow_neg_three_halves {s : ℝ} (hs : 0 < s) :
    ∫⁻ r in Ioi s, ENNReal.ofReal (r ^ (-3 / 2 : ℝ)) = ENNReal.ofReal (2 * s ^ (-1 / 2 : ℝ)) := by
  have hint : IntegrableOn (fun r : ℝ ↦ r ^ (-3 / 2 : ℝ)) (Ioi s) volume :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hs
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_mem measurableSet_Ioi).mono fun r hr ↦ Real.rpow_nonneg (hs.trans hr).le _),
    integral_Ioi_rpow_of_lt (by norm_num) hs]
  congr 1
  rw [show (-3 / 2 : ℝ) + 1 = -1 / 2 by norm_num]
  ring

private def sliceGradSq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ))
    (s : ℝ) (x : E) : ℝ≥0∞ :=
  ENNReal.ofReal (‖fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) (WithLp.toLp 2 (s, x))‖ ^ 2)

private def sliceEnergy
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E]
    (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) (s : ℝ) : ℝ≥0∞ :=
  ∫⁻ x : E, sliceGradSq φ s x

private lemma measurable_sliceGradSq
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E]
    (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) :
    Measurable (Function.uncurry (sliceGradSq φ)) := by
  have hφ_cd : ContDiff ℝ 1 (φ : WithLp 2 (ℝ × E) → ℝ) := φ.contDiff.of_le (by simp)
  have hc : Continuous fun p : ℝ × E ↦
      ‖fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) (WithLp.toLp 2 p)‖ ^ 2 :=
    ((hφ_cd.continuous_fderiv one_ne_zero).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous).norm.pow 2
  exact hc.measurable.ennreal_ofReal

private lemma measurable_sliceEnergy
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E]
    (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) :
    Measurable (sliceEnergy φ) :=
  (measurable_sliceGradSq φ).lintegral_prod_right

private lemma lintegral_setLIntegral_swap_vertical
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E]
    {F : ℝ → E → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) (r : ℝ) :
    (∫⁻ y : E, ∫⁻ s in Ioo (0 : ℝ) r, ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * F s y) =
      ∫⁻ s in Ioo (0 : ℝ) r, ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * ∫⁻ y : E, F s y := by
  have hm : Measurable (Function.uncurry fun y : E ↦ fun s : ℝ ↦
      ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * F s y) :=
    ((measurable_snd.pow_const (1 / 2 : ℝ)).ennreal_ofReal).mul (hF.comp measurable_swap)
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  exact lintegral_const_mul _ (hF.comp (measurable_const.prodMk measurable_id))

private lemma lintegral_setLIntegral_swap_horizontal
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E]
    {F : E → ℝ≥0∞} (hF : Measurable F) (h : E) :
    (∫⁻ y : E, ∫⁻ t in Ioo (0 : ℝ) 1, F (y + t • h)) = ∫⁻ y : E, F y := by
  have hm : Measurable (Function.uncurry fun y : E ↦ fun t : ℝ ↦ F (y + t • h)) :=
    hF.comp (measurable_fst.add (measurable_snd.smul_const h))
  rw [lintegral_lintegral_swap hm.aemeasurable]
  calc (∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ y : E, F (y + t • h))
      = ∫⁻ _t in Ioo (0 : ℝ) 1, ∫⁻ y : E, F y :=
        setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ lintegral_add_right_eq_self F (t • h)
    _ = ∫⁻ y : E, F y := by
        rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one]

private lemma vertical_lintegral_le
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E]
    (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) {r : ℝ} (hr : 0 < r) :
    (∫⁻ y : E,
        ENNReal.ofReal (|φ (WithLp.toLp 2 (r, y)) - φ (WithLp.toLp 2 (0, y))| ^ 2)) ≤
      ENNReal.ofReal (2 * r ^ (1 / 2 : ℝ)) *
        ∫⁻ s in Ioo 0 r, ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * sliceEnergy φ s := by
  have hF_meas := measurable_sliceGradSq φ
  have hm_out : Measurable fun y : E ↦
      ∫⁻ s in Ioo (0 : ℝ) r, ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * sliceGradSq φ s y :=
    (((measurable_snd.pow_const (1 / 2 : ℝ)).ennreal_ofReal).mul
      (hF_meas.comp measurable_swap)).lintegral_prod_right
  calc (∫⁻ y : E,
        ENNReal.ofReal (|φ (WithLp.toLp 2 (r, y)) - φ (WithLp.toLp 2 (0, y))| ^ 2))
      ≤ ∫⁻ y : E, ENNReal.ofReal (2 * r ^ (1 / 2 : ℝ)) *
          ∫⁻ s in Ioo 0 r, ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * sliceGradSq φ s y := by
        refine lintegral_mono fun y ↦ (ofReal_sq_sub_vertical_le φ y hr).trans_eq ?_
        congr 1
        refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        exact ENNReal.ofReal_mul (Real.rpow_nonneg hs.1.le _)
    _ = ENNReal.ofReal (2 * r ^ (1 / 2 : ℝ)) *
          ∫⁻ y : E, ∫⁻ s in Ioo 0 r, ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * sliceGradSq φ s y :=
        lintegral_const_mul _ hm_out
    _ = ENNReal.ofReal (2 * r ^ (1 / 2 : ℝ)) *
          ∫⁻ s in Ioo 0 r, ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * sliceEnergy φ s := by
        rw [lintegral_setLIntegral_swap_vertical hF_meas r]; rfl

private lemma measurable_slice_right {E : Type*} [MeasurableSpace E]
    {F : ℝ → E → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) (r : ℝ) :
    Measurable (F r) :=
  hF.comp (measurable_const.prodMk measurable_id)

private lemma horizontal_lintegral_le
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E]
    (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) (h : E) (r : ℝ) :
    (∫⁻ y : E,
        ENNReal.ofReal (|φ (WithLp.toLp 2 (r, y + h)) - φ (WithLp.toLp 2 (r, y))| ^ 2)) ≤
      ENNReal.ofReal (‖h‖ ^ 2) * sliceEnergy φ r := by
  have hFr : Measurable (sliceGradSq φ r) :=
    measurable_slice_right (measurable_sliceGradSq φ) r
  have hm_out : Measurable fun y : E ↦ ∫⁻ t in Ioo (0 : ℝ) 1, sliceGradSq φ r (y + t • h) :=
    (show Measurable (Function.uncurry fun (y : E) (t : ℝ) ↦ sliceGradSq φ r (y + t • h)) from
      hFr.comp (measurable_fst.add (measurable_snd.smul_const h))).lintegral_prod_right
  calc (∫⁻ y : E,
        ENNReal.ofReal (|φ (WithLp.toLp 2 (r, y + h)) - φ (WithLp.toLp 2 (r, y))| ^ 2))
      ≤ ∫⁻ y : E, ENNReal.ofReal (‖h‖ ^ 2) *
          ∫⁻ t in Ioo (0 : ℝ) 1, sliceGradSq φ r (y + t • h) :=
        lintegral_mono fun y ↦ ofReal_sq_sub_horizontal_le φ y h r
    _ = ENNReal.ofReal (‖h‖ ^ 2) *
          ∫⁻ y : E, ∫⁻ t in Ioo (0 : ℝ) 1, sliceGradSq φ r (y + t • h) :=
        lintegral_const_mul _ hm_out
    _ = ENNReal.ofReal (‖h‖ ^ 2) * sliceEnergy φ r := by
        rw [lintegral_setLIntegral_swap_horizontal hFr h]; rfl

private lemma planeHalfSeminormLint_inner_le
    (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × Plane2))), ℝ)) {h : Plane2} (hr : 0 < ‖h‖) :
    (∫⁻ y : Plane2,
        ENNReal.ofReal (|φ (WithLp.toLp 2 (0, y + h)) - φ (WithLp.toLp 2 (0, y))| ^ 2 / ‖h‖ ^ 3)) ≤
      ENNReal.ofReal (12 * ‖h‖ ^ (-5 / 2 : ℝ)) *
          (∫⁻ s in Ioo 0 ‖h‖, ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * sliceEnergy φ s) +
        ENNReal.ofReal (3 * ‖h‖⁻¹) * sliceEnergy φ ‖h‖ := by
  set r : ℝ := ‖h‖
  have hpt : ∀ y : Plane2,
      ENNReal.ofReal (|φ (WithLp.toLp 2 (0, y + h)) - φ (WithLp.toLp 2 (0, y))| ^ 2 / r ^ 3) ≤
        ENNReal.ofReal (3 / r ^ 3) *
          (ENNReal.ofReal (|φ (WithLp.toLp 2 (r, y + h)) - φ (WithLp.toLp 2 (0, y + h))| ^ 2) +
           ENNReal.ofReal (|φ (WithLp.toLp 2 (r, y + h)) - φ (WithLp.toLp 2 (r, y))| ^ 2) +
           ENNReal.ofReal (|φ (WithLp.toLp 2 (r, y)) - φ (WithLp.toLp 2 (0, y))| ^ 2)) := by
    intro y
    have htri : |φ (WithLp.toLp 2 (0, y + h)) - φ (WithLp.toLp 2 (0, y))| ^ 2 ≤
        3 * (|φ (WithLp.toLp 2 (r, y + h)) - φ (WithLp.toLp 2 (0, y + h))| ^ 2 +
             |φ (WithLp.toLp 2 (r, y + h)) - φ (WithLp.toLp 2 (r, y))| ^ 2 +
             |φ (WithLp.toLp 2 (r, y)) - φ (WithLp.toLp 2 (0, y))| ^ 2) := by
      set a := φ (WithLp.toLp 2 (r, y + h)) - φ (WithLp.toLp 2 (0, y + h))
      set b := φ (WithLp.toLp 2 (r, y + h)) - φ (WithLp.toLp 2 (r, y))
      set c := φ (WithLp.toLp 2 (r, y)) - φ (WithLp.toLp 2 (0, y))
      have hdecomp : φ (WithLp.toLp 2 (0, y + h)) - φ (WithLp.toLp 2 (0, y)) = -a + b + c := by
        dsimp only [a, b, c]; ring
      rw [sq_abs, sq_abs, sq_abs, sq_abs, hdecomp]
      nlinarith [sq_nonneg (-a - b), sq_nonneg (b - c), sq_nonneg (c + a)]
    have hdiv : |φ (WithLp.toLp 2 (0, y + h)) - φ (WithLp.toLp 2 (0, y))| ^ 2 / r ^ 3 ≤
        (3 / r ^ 3) * (|φ (WithLp.toLp 2 (r, y + h)) - φ (WithLp.toLp 2 (0, y + h))| ^ 2 +
          |φ (WithLp.toLp 2 (r, y + h)) - φ (WithLp.toLp 2 (r, y))| ^ 2 +
          |φ (WithLp.toLp 2 (r, y)) - φ (WithLp.toLp 2 (0, y))| ^ 2) := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right htri (by positivity)
    calc ENNReal.ofReal (|φ (WithLp.toLp 2 (0, y + h)) - φ (WithLp.toLp 2 (0, y))| ^ 2 / r ^ 3)
        ≤ ENNReal.ofReal ((3 / r ^ 3) *
            (|φ (WithLp.toLp 2 (r, y + h)) - φ (WithLp.toLp 2 (0, y + h))| ^ 2 +
             |φ (WithLp.toLp 2 (r, y + h)) - φ (WithLp.toLp 2 (r, y))| ^ 2 +
             |φ (WithLp.toLp 2 (r, y)) - φ (WithLp.toLp 2 (0, y))| ^ 2)) :=
          ENNReal.ofReal_le_ofReal hdiv
      _ = ENNReal.ofReal (3 / r ^ 3) *
            (ENNReal.ofReal (|φ (WithLp.toLp 2 (r, y + h)) - φ (WithLp.toLp 2 (0, y + h))| ^ 2) +
             ENNReal.ofReal (|φ (WithLp.toLp 2 (r, y + h)) - φ (WithLp.toLp 2 (r, y))| ^ 2) +
             ENNReal.ofReal (|φ (WithLp.toLp 2 (r, y)) - φ (WithLp.toLp 2 (0, y))| ^ 2)) := by
          rw [ENNReal.ofReal_mul (p := 3 / r ^ 3) (by positivity),
            ENNReal.ofReal_add (by positivity) (sq_nonneg _),
            ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  have hV_int := vertical_lintegral_le φ hr
  have hH_int := horizontal_lintegral_le φ h r
  have hV_shift : (∫⁻ y : Plane2,
      ENNReal.ofReal (|φ (WithLp.toLp 2 (r, y + h)) - φ (WithLp.toLp 2 (0, y + h))| ^ 2)) =
      ∫⁻ y : Plane2,
        ENNReal.ofReal (|φ (WithLp.toLp 2 (r, y)) - φ (WithLp.toLp 2 (0, y))| ^ 2) :=
    lintegral_add_right_eq_self (fun y ↦
      ENNReal.ofReal (|φ (WithLp.toLp 2 (r, y)) - φ (WithLp.toLp 2 (0, y))| ^ 2)) h
  have hcont_slice (t : ℝ) (v : Plane2) :
      Continuous fun y : Plane2 ↦ φ (WithLp.toLp 2 (t, y + v)) :=
    φ.continuous.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Plane2).symm.continuous.comp
      (continuous_const.prodMk (continuous_id.add continuous_const)))
  have hm_t1 : Measurable fun y : Plane2 ↦
      ENNReal.ofReal (|φ (WithLp.toLp 2 (r, y + h)) - φ (WithLp.toLp 2 (0, y + h))| ^ 2) :=
    (((hcont_slice r h).sub (hcont_slice 0 h)).abs.pow 2).measurable.ennreal_ofReal
  have hm_t2 : Measurable fun y : Plane2 ↦
      ENNReal.ofReal (|φ (WithLp.toLp 2 (r, y + h)) - φ (WithLp.toLp 2 (r, y))| ^ 2) := by
    have h0 : Continuous fun y : Plane2 ↦ φ (WithLp.toLp 2 (r, y)) := by
      simpa using hcont_slice r 0
    exact (((hcont_slice r h).sub h0).abs.pow 2).measurable.ennreal_ofReal
  have hm_t3 : Measurable fun y : Plane2 ↦
      ENNReal.ofReal (|φ (WithLp.toLp 2 (r, y)) - φ (WithLp.toLp 2 (0, y))| ^ 2) := by
    have h1 : Continuous fun y : Plane2 ↦ φ (WithLp.toLp 2 (r, y)) := by
      simpa using hcont_slice r 0
    have h2 : Continuous fun y : Plane2 ↦ φ (WithLp.toLp 2 (0, y)) := by
      simpa using hcont_slice 0 0
    exact ((h1.sub h2).abs.pow 2).measurable.ennreal_ofReal
  have hm12 : Measurable fun y : Plane2 ↦
      ENNReal.ofReal (|φ (WithLp.toLp 2 (r, y + h)) - φ (WithLp.toLp 2 (0, y + h))| ^ 2) +
        ENNReal.ofReal (|φ (WithLp.toLp 2 (r, y + h)) - φ (WithLp.toLp 2 (r, y))| ^ 2) :=
    hm_t1.add hm_t2
  have hm123 : Measurable fun y : Plane2 ↦
      ENNReal.ofReal (|φ (WithLp.toLp 2 (r, y + h)) - φ (WithLp.toLp 2 (0, y + h))| ^ 2) +
        ENNReal.ofReal (|φ (WithLp.toLp 2 (r, y + h)) - φ (WithLp.toLp 2 (r, y))| ^ 2) +
        ENNReal.ofReal (|φ (WithLp.toLp 2 (r, y)) - φ (WithLp.toLp 2 (0, y))| ^ 2) :=
    hm12.add hm_t3
  calc (∫⁻ y : Plane2,
        ENNReal.ofReal (|φ (WithLp.toLp 2 (0, y + h)) - φ (WithLp.toLp 2 (0, y))| ^ 2 / r ^ 3))
      ≤ ENNReal.ofReal (3 / r ^ 3) *
          ((∫⁻ y : Plane2,
              ENNReal.ofReal (|φ (WithLp.toLp 2 (r, y + h)) - φ (WithLp.toLp 2 (0, y + h))| ^ 2)) +
           (∫⁻ y : Plane2,
              ENNReal.ofReal (|φ (WithLp.toLp 2 (r, y + h)) - φ (WithLp.toLp 2 (r, y))| ^ 2)) +
           (∫⁻ y : Plane2,
              ENNReal.ofReal (|φ (WithLp.toLp 2 (r, y)) - φ (WithLp.toLp 2 (0, y))| ^ 2))) := by
        rw [← lintegral_add_left hm_t1, ← lintegral_add_left hm12, ← lintegral_const_mul _ hm123]
        exact lintegral_mono hpt
    _ ≤ ENNReal.ofReal (3 / r ^ 3) *
          (ENNReal.ofReal (2 * r ^ (1 / 2 : ℝ)) *
              (∫⁻ s in Ioo 0 r, ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * sliceEnergy φ s) +
            ENNReal.ofReal (r ^ 2) * sliceEnergy φ r +
            ENNReal.ofReal (2 * r ^ (1 / 2 : ℝ)) *
              (∫⁻ s in Ioo 0 r, ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * sliceEnergy φ s)) := by
        rw [hV_shift]; gcongr
    _ = ENNReal.ofReal (12 * r ^ (-5 / 2 : ℝ)) *
            (∫⁻ s in Ioo 0 r, ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * sliceEnergy φ s) +
          ENNReal.ofReal (3 * r⁻¹) * sliceEnergy φ r := by
        have hc1 : ENNReal.ofReal (3 / r ^ 3) *
            (ENNReal.ofReal (2 * r ^ (1 / 2 : ℝ)) + ENNReal.ofReal (2 * r ^ (1 / 2 : ℝ))) =
            ENNReal.ofReal (12 * r ^ (-5 / 2 : ℝ)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hpow : r ^ (-5 / 2 : ℝ) = r ^ (1 / 2 : ℝ) / r ^ 3 := by
            rw [← Real.rpow_natCast r 3, ← Real.rpow_sub hr]; norm_num
          rw [hpow]; ring
        have hc2 : ENNReal.ofReal (3 / r ^ 3) * ENNReal.ofReal (r ^ 2) =
            ENNReal.ofReal (3 * r⁻¹) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp [hr.ne']
        set V := ∫⁻ s in Ioo 0 r, ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * sliceEnergy φ s
        calc ENNReal.ofReal (3 / r ^ 3) *
              (ENNReal.ofReal (2 * r ^ (1 / 2 : ℝ)) * V + ENNReal.ofReal (r ^ 2) * sliceEnergy φ r +
                ENNReal.ofReal (2 * r ^ (1 / 2 : ℝ)) * V)
            = (ENNReal.ofReal (3 / r ^ 3) *
                (ENNReal.ofReal (2 * r ^ (1 / 2 : ℝ)) + ENNReal.ofReal (2 * r ^ (1 / 2 : ℝ)))) * V +
              (ENNReal.ofReal (3 / r ^ 3) * ENNReal.ofReal (r ^ 2)) * sliceEnergy φ r := by ring
          _ = ENNReal.ofReal (12 * r ^ (-5 / 2 : ℝ)) * V +
              ENNReal.ofReal (3 * r⁻¹) * sliceEnergy φ r := by rw [hc1, hc2]

private lemma measurable_radial_vertical_term {E : ℝ → ℝ≥0∞} (hE_meas : Measurable E) :
    Measurable fun r : ℝ ↦
      ∫⁻ s in Ioo 0 r, ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * E s := by
  have hm : Measurable fun p : ℝ × ℝ ↦
      Set.indicator ({p : ℝ × ℝ | (0 : ℝ) < p.2} ∩ {p : ℝ × ℝ | p.2 < p.1})
        (fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.2 ^ (1 / 2 : ℝ)) * E p.2) p :=
    ((measurable_snd.pow_const _).ennreal_ofReal.mul (hE_meas.comp measurable_snd)).indicator
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_fst))
  have heq_fn : (fun r : ℝ ↦ ∫⁻ s in Ioo 0 r, ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * E s) =
      fun r : ℝ ↦ ∫⁻ s : ℝ,
        Set.indicator ({p : ℝ × ℝ | (0 : ℝ) < p.2} ∩ {p : ℝ × ℝ | p.2 < p.1})
          (fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.2 ^ (1 / 2 : ℝ)) * E p.2) (r, s) := by
    ext r
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun s ↦ ?_
    by_cases h0 : (0 : ℝ) < s <;> by_cases h1' : s < r <;> simp [h0, h1']
  rw [heq_fn]
  exact hm.lintegral_prod_right

private lemma radial_integral_vertical_add_horizontal {E : ℝ → ℝ≥0∞} (hE_meas : Measurable E) :
    (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r *
        (ENNReal.ofReal (12 * r ^ (-5 / 2 : ℝ)) *
            (∫⁻ s in Ioo 0 r, ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * E s) +
          ENNReal.ofReal (3 * r⁻¹) * E r)) =
      27 * ∫⁻ s in Ioi (0 : ℝ), E s := by
  have hrad_vert : (∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal r * (ENNReal.ofReal (12 * r ^ (-5 / 2 : ℝ)) *
        ∫⁻ s in Ioo 0 r, ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * E s)) =
      24 * ∫⁻ s in Ioi (0 : ℝ), E s := by
    have hrew : ∀ r ∈ Ioi (0 : ℝ),
        ENNReal.ofReal r * (ENNReal.ofReal (12 * r ^ (-5 / 2 : ℝ)) *
          ∫⁻ s in Ioo 0 r, ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * E s) =
        ∫⁻ s in Ioi (0 : ℝ),
          Set.indicator {p : ℝ × ℝ | p.2 < p.1}
            (fun p ↦ ENNReal.ofReal (12 * p.1 ^ (-3 / 2 : ℝ)) *
              (ENNReal.ofReal (p.2 ^ (1 / 2 : ℝ)) * E p.2)) (r, s) := by
      intro r hr
      have hmul_r : ENNReal.ofReal r * ENNReal.ofReal (12 * r ^ (-5 / 2 : ℝ)) =
          ENNReal.ofReal (12 * r ^ (-3 / 2 : ℝ)) := by
        rw [← ENNReal.ofReal_mul hr.le]
        congr 1
        have hp : r * r ^ (-5 / 2 : ℝ) = r ^ (-3 / 2 : ℝ) := by
          conv_lhs => arg 1; rw [← Real.rpow_one r]
          rw [← Real.rpow_add hr]; norm_num
        linarith
      have hm_s : Measurable fun s : ℝ ↦ ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * E s :=
        (measurable_id.pow_const _).ennreal_ofReal.mul hE_meas
      rw [← mul_assoc, hmul_r, ← lintegral_const_mul _ hm_s]
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun s ↦ ?_
      by_cases h0 : (0 : ℝ) < s <;> by_cases hlt : s < r <;> simp [h0, hlt]
    rw [setLIntegral_congr_fun measurableSet_Ioi hrew]
    let Krs : ℝ → ℝ → ℝ≥0∞ := fun r s ↦
      Set.indicator {p : ℝ × ℝ | p.2 < p.1}
        (fun p : ℝ × ℝ ↦ ENNReal.ofReal (12 * p.1 ^ (-3 / 2 : ℝ)) *
          (ENNReal.ofReal (p.2 ^ (1 / 2 : ℝ)) * E p.2)) (r, s)
    have hswap_meas : Measurable (Function.uncurry Krs) :=
      ((measurable_const.mul (measurable_fst.pow_const _)).ennreal_ofReal.mul
        ((measurable_snd.pow_const _).ennreal_ofReal.mul (hE_meas.comp measurable_snd))).indicator
        (measurableSet_lt measurable_snd measurable_fst)
    change ∫⁻ r in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ), Krs r s = 24 * ∫⁻ s in Ioi (0 : ℝ), E s
    rw [lintegral_lintegral_swap hswap_meas.aemeasurable]
    have hinner_s : ∀ s ∈ Ioi (0 : ℝ), (∫⁻ r in Ioi (0 : ℝ), Krs r s) = 24 * E s := by
      intro s hs
      have hcut : (∫⁻ r in Ioi (0 : ℝ), Krs r s) =
          ∫⁻ r in Ioi s, ENNReal.ofReal (12 * r ^ (-3 / 2 : ℝ)) *
            (ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * E s) := by
        dsimp only [Krs]
        rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
        refine lintegral_congr fun r ↦ ?_
        by_cases hsr : s < r
        · have hr0 : (0 : ℝ) < r := hs.trans hsr
          simp [hsr, hr0]
        · simp [hsr]
      have hmr : Measurable fun r : ℝ ↦ ENNReal.ofReal (12 * r ^ (-3 / 2 : ℝ)) :=
        (measurable_const.mul (measurable_id.pow_const (-3 / 2 : ℝ))).ennreal_ofReal
      rw [hcut, lintegral_mul_const _ hmr]
      have h12 : (∫⁻ r in Ioi s, ENNReal.ofReal (12 * r ^ (-3 / 2 : ℝ))) =
          ENNReal.ofReal 12 * ∫⁻ r in Ioi s, ENNReal.ofReal (r ^ (-3 / 2 : ℝ)) := by
        have hmp : Measurable fun r : ℝ ↦ ENNReal.ofReal (r ^ (-3 / 2 : ℝ)) :=
          (measurable_id.pow_const (-3 / 2 : ℝ)).ennreal_ofReal
        rw [← lintegral_const_mul _ hmp]
        exact setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦
          ENNReal.ofReal_mul (by norm_num)
      have hs0 : (0 : ℝ) < s := hs
      rw [h12, lintegral_Ioi_rpow_neg_three_halves hs0, ← mul_assoc,
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
      have hcancel : 12 * (2 * s ^ (-1 / 2 : ℝ)) * s ^ (1 / 2 : ℝ) = 24 := by
        have hp : s ^ (-1 / 2 : ℝ) * s ^ (1 / 2 : ℝ) = 1 := by
          rw [← Real.rpow_add hs, show (-1 / 2 : ℝ) + 1 / 2 = 0 by norm_num, Real.rpow_zero]
        linarith
      rw [hcancel]
      norm_num
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner_s, lintegral_const_mul _ hE_meas]
  have hrad_hor : (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * (ENNReal.ofReal (3 * r⁻¹) * E r)) =
      3 * ∫⁻ r in Ioi (0 : ℝ), E r := by
    rw [← lintegral_const_mul _ hE_meas]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul hr.le, show r * (3 * r⁻¹) = 3 by field_simp [hr.ne']]
    norm_num
  have hsplit : ∀ r : ℝ, ENNReal.ofReal r *
      (ENNReal.ofReal (12 * r ^ (-5 / 2 : ℝ)) *
          (∫⁻ s in Ioo 0 r, ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * E s) +
        ENNReal.ofReal (3 * r⁻¹) * E r) =
      ENNReal.ofReal r * (ENNReal.ofReal (12 * r ^ (-5 / 2 : ℝ)) *
        ∫⁻ s in Ioo 0 r, ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * E s) +
      ENNReal.ofReal r * (ENNReal.ofReal (3 * r⁻¹) * E r) := fun r ↦ mul_add _ _ _
  simp_rw [hsplit]
  have hm1 : Measurable fun r : ℝ ↦
      ENNReal.ofReal r * (ENNReal.ofReal (12 * r ^ (-5 / 2 : ℝ)) *
        ∫⁻ s in Ioo 0 r, ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * E s) :=
    measurable_id.ennreal_ofReal.mul
      ((measurable_const.mul (measurable_id.pow_const (-5 / 2 : ℝ))).ennreal_ofReal.mul
        (measurable_radial_vertical_term hE_meas))
  rw [lintegral_add_left hm1, hrad_vert, hrad_hor, ← add_mul]
  norm_num

private lemma lintegral_sliceEnergy_le_w1p
    (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × Plane2))), ℝ)) :
    (∫⁻ s in Ioi (0 : ℝ), sliceEnergy φ s) ≤
      ENNReal.ofReal (‖W1p.ofTestFunctionₗ volume ⊤ 2 φ‖ ^ 2) := by
  have hφ_cd : ContDiff ℝ 1 (φ : WithLp 2 (ℝ × Plane2) → ℝ) := φ.contDiff.of_le (by simp)
  have hstep1 : (∫⁻ s in Ioi (0 : ℝ), sliceEnergy φ s) ≤ ∫⁻ s : ℝ, sliceEnergy φ s := by
    simpa [Measure.restrict_univ] using lintegral_mono_set (subset_univ (Ioi (0 : ℝ)))
  have hprod : (∫⁻ s : ℝ, sliceEnergy φ s) =
      ∫⁻ x : WithLp 2 (ℝ × Plane2),
        ENNReal.ofReal (‖fderiv ℝ (φ : WithLp 2 (ℝ × Plane2) → ℝ) x‖ ^ 2) := by
    have hun : (∫⁻ s : ℝ, sliceEnergy φ s) =
        ∫⁻ s : ℝ, ∫⁻ y : Plane2, Function.uncurry (sliceGradSq φ) (s, y) := rfl
    rw [hun, ← lintegral_prod _ (measurable_sliceGradSq φ).aemeasurable]
    have hmp := WithLp.volume_preserving_toLp ℝ Plane2
    exact hmp.lintegral_comp_emb (MeasurableEquiv.toLp 2 (ℝ × Plane2)).measurableEmbedding
      (fun x ↦ ENNReal.ofReal (‖fderiv ℝ (φ : WithLp 2 (ℝ × Plane2) → ℝ) x‖ ^ 2))
  have hgrad_eq : (∫⁻ x : WithLp 2 (ℝ × Plane2),
      ENNReal.ofReal (‖fderiv ℝ (φ : WithLp 2 (ℝ × Plane2) → ℝ) x‖ ^ 2)) =
      ENNReal.ofReal (‖W1p.gradient (W1p.ofTestFunctionₗ volume ⊤ 2 φ)‖ ^ 2) := by
    have hint : Integrable (fun x : WithLp 2 (ℝ × Plane2) ↦
        ‖fderiv ℝ (φ : WithLp 2 (ℝ × Plane2) → ℝ) x‖ ^ 2) volume := by
      have hc : Continuous fun x : WithLp 2 (ℝ × Plane2) ↦
          ‖fderiv ℝ (φ : WithLp 2 (ℝ × Plane2) → ℝ) x‖ ^ 2 :=
        (hφ_cd.continuous_fderiv one_ne_zero).norm.pow 2
      have hs : HasCompactSupport fun x : WithLp 2 (ℝ × Plane2) ↦
          ‖fderiv ℝ (φ : WithLp 2 (ℝ × Plane2) → ℝ) x‖ ^ 2 :=
        (φ.hasCompactSupport.fderiv ℝ).mono fun x hx hz ↦
          hx (by simp [hz])
      exact hc.integrable_of_hasCompactSupport hs
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    congr 1
    have hgi := W1p.integral_norm_gradient_sq_eq_norm_gradient_sq
      (W1p.ofTestFunctionₗ volume ⊤ 2 φ)
    simp only [Opens.coe_top, Measure.restrict_univ] at hgi
    rw [← hgi]
    refine integral_congr_ae ?_
    have hgae := gradientTestFunctionLp_apply_ae (mu := volume) (2 : ℝ≥0∞) φ
    simp only [Opens.coe_top, Measure.restrict_univ] at hgae
    filter_upwards [hgae] with x hx
    rw [W1p.gradient_ofTestFunctionₗ, hx, norm_gradient_eq_norm_fderiv]
  refine hstep1.trans ?_
  rw [hprod, hgrad_eq]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
    (W1p.norm_gradient_le (W1p.ofTestFunctionₗ volume ⊤ 2 φ)) 2)

private lemma planeHalfSeminormLint_ofTestFunction_le
    (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × Plane2))), ℝ)) :
    planeHalfSeminormLint (fun y ↦ φ (WithLp.toLp 2 (0, y))) ≤
      27 * planeSphereMeasure *
        ENNReal.ofReal (‖W1p.ofTestFunctionₗ volume ⊤ 2 φ‖ ^ 2) := by
  have hE_meas := measurable_sliceEnergy φ
  let g : Plane2 → ℝ := fun y ↦ φ (WithLp.toLp 2 (0, y))
  have hg_cont : Continuous g :=
    φ.continuous.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Plane2).symm.continuous.comp
      (continuous_const.prodMk continuous_id))
  have hchange : planeHalfSeminormLint g =
      ∫⁻ h : Plane2, ∫⁻ y : Plane2,
        ENNReal.ofReal (|g (y + h) - g y| ^ 2 / ‖h‖ ^ 3) := by
    rw [planeHalfSeminormLint]
    have hmeas1 : Measurable fun z : Plane2 × Plane2 ↦
        ENNReal.ofReal (|g z.1 - g z.2| ^ 2 / ‖z.1 - z.2‖ ^ 3) :=
      ((((hg_cont.comp continuous_fst).sub (hg_cont.comp continuous_snd)).abs.pow 2).measurable.div
        (((continuous_fst.sub continuous_snd).norm.pow 3).measurable)).ennreal_ofReal
    rw [lintegral_prod_symm _ hmeas1.aemeasurable]
    have hshift : ∀ y : Plane2,
        (∫⁻ x : Plane2, ENNReal.ofReal (|g x - g y| ^ 2 / ‖x - y‖ ^ 3)) =
          ∫⁻ h : Plane2, ENNReal.ofReal (|g (y + h) - g y| ^ 2 / ‖h‖ ^ 3) := fun y ↦ by
      rw [← lintegral_add_left_eq_self (fun x : Plane2 ↦
        ENNReal.ofReal (|g x - g y| ^ 2 / ‖x - y‖ ^ 3)) y]
      refine lintegral_congr fun h ↦ by simp
    simp_rw [hshift]
    have hmeas2 : Measurable fun p : Plane2 × Plane2 ↦
        ENNReal.ofReal (|g (p.1 + p.2) - g p.1| ^ 2 / ‖p.2‖ ^ 3) :=
      ((((hg_cont.comp (continuous_fst.add continuous_snd)).sub
        (hg_cont.comp continuous_fst)).abs.pow 2).measurable.div
        ((continuous_snd.norm.pow 3).measurable)).ennreal_ofReal
    exact lintegral_lintegral_swap hmeas2.aemeasurable
  let R : ℝ → ℝ≥0∞ := fun r ↦
    ENNReal.ofReal (12 * r ^ (-5 / 2 : ℝ)) *
        (∫⁻ s in Ioo 0 r, ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * sliceEnergy φ s) +
      ENNReal.ofReal (3 * r⁻¹) * sliceEnergy φ r
  have hR_meas : Measurable R :=
    ((measurable_const.mul (measurable_id.pow_const _)).ennreal_ofReal.mul
      (measurable_radial_vertical_term hE_meas)).add
      ((measurable_const.mul measurable_inv).ennreal_ofReal.mul hE_meas)
  have hpolar : planeHalfSeminormLint g ≤
      planeSphereMeasure * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * R r := by
    rw [hchange]
    have hstep1 : (∫⁻ h : Plane2, ∫⁻ y : Plane2,
        ENNReal.ofReal (|g (y + h) - g y| ^ 2 / ‖h‖ ^ 3)) ≤
        ∫⁻ h : Plane2, R ‖h‖ := by
      refine lintegral_mono_ae ?_
      have hne0 : ∀ᵐ h : Plane2 ∂volume, h ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [hne0] with h hh
      exact planeHalfSeminormLint_inner_le φ (norm_pos_iff.mpr hh)
    refine hstep1.trans_eq ?_
    rw [lintegral_eq_lintegral_toSphere_lintegral_Ioi (f := fun h : Plane2 ↦ R ‖h‖)
      (hR_meas.comp continuous_norm.measurable)]
    have hfin : Module.finrank ℝ Plane2 - 1 = 1 := by simp [Plane2]
    simp_rw [hfin, pow_one]
    have hinner_const : ∀ u : sphere (0 : Plane2) 1,
        (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * R ‖r • (u : Plane2)‖) =
          ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * R r := fun u ↦
      setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by
        rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hr.le]
    simp_rw [hinner_const, lintegral_const, planeSphereMeasure, mul_comm]
  calc planeHalfSeminormLint g
      ≤ planeSphereMeasure * (27 * ∫⁻ s in Ioi (0 : ℝ), sliceEnergy φ s) := by
        rw [← radial_integral_vertical_add_horizontal hE_meas]; exact hpolar
    _ = 27 * planeSphereMeasure * ∫⁻ s in Ioi (0 : ℝ), sliceEnergy φ s := by ring
    _ ≤ 27 * planeSphereMeasure * ENNReal.ofReal (‖W1p.ofTestFunctionₗ volume ⊤ 2 φ‖ ^ 2) := by
        have h := lintegral_sliceEnergy_le_w1p φ; gcongr

/-! ### Full $W^{1,2}(\mathbb{R} \times \mathbb{R}^2) \to H^{1/2}(\mathbb{R}^2)$ trace inequality -/

private lemma exists_testFunction_seq_tendsto_w1p_and_trace
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E]
    (u : W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ 2) :
    ∃ ψ : ℕ → 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ),
      Tendsto (fun k ↦ W1p.ofTestFunctionₗ volume ⊤ 2 (ψ k)) atTop (𝓝 u) ∧
      ∀ᵐ y : E,
        Tendsto (fun k ↦ ψ k (WithLp.toLp 2 (0, y))) atTop
          (𝓝 (W1p.hyperplaneTrace (ENNReal.ofNat_ne_top (n := 2)) 0 u y)) := by
  have hp2 : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  obtain ⟨v, hv, htend_v⟩ := mem_closure_iff_seq_limit.mp
    (W1p.denseRange_ofTestFunctionₗ_top
      (mu := (volume : Measure (WithLp 2 (ℝ × E)))) (p := 2) hp2 u)
  choose φ hφ using hv
  have htend_w : Tendsto (fun n ↦ W1p.ofTestFunctionₗ volume ⊤ 2 (φ n)) atTop (𝓝 u) := by
    simpa only [hφ] using htend_v
  have htend_tr : Tendsto (fun n ↦ W1p.hyperplaneTrace hp2 0 (W1p.ofTestFunctionₗ volume ⊤ 2 (φ n)))
      atTop (𝓝 (W1p.hyperplaneTrace hp2 0 u)) :=
    ((W1p.hyperplaneTrace hp2 0).continuous.tendsto u).comp htend_w
  obtain ⟨ns, hns_mono, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp htend_tr).exists_seq_tendsto_ae
  refine ⟨fun k ↦ φ (ns k), htend_w.comp hns_mono.tendsto_atTop, ?_⟩
  have hae_eval : ∀ k : ℕ, ∀ᵐ y : E,
      W1p.hyperplaneTrace hp2 0 (W1p.ofTestFunctionₗ volume ⊤ 2 (φ (ns k))) y =
        φ (ns k) (WithLp.toLp 2 (0, y)) := fun k ↦
    W1p.hyperplaneTrace_ofTestFunction_apply_ae hp2 0 (φ (ns k))
  filter_upwards [hns_ae, ae_all_iff.mpr hae_eval] with y hy hev
  exact hy.congr fun k ↦ hev k

/-- **Gagliardo hyperplane trace inequality.** For every
$u \in W^{1,2}(\mathbb{R} \times \mathbb{R}^2)$, the hyperplane trace
`TauCeti.W1p.hyperplaneTrace` at $t = 0$ satisfies the $H^{1/2}(\mathbb{R}^2)$ Gagliardo seminorm
bound `gagliardoSeminorm 2 (1 / 2) 2 univ volume (hyperplaneTrace u) ≤ C * ENNReal.ofReal ‖u‖`
for an explicit universal finite constant `C`. -/
theorem gagliardoHalfSpaceLintegral_hyperplaneTrace_le
    (u : W1p (volume : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))) ⊤ 2) :
    gagliardoSeminorm 2 (1 / 2) 2 univ volume
        (W1p.hyperplaneTrace (ENNReal.ofNat_ne_top (n := 2)) 0 u) ^ (2 : ℝ) ≤
      27 * ((volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere univ) *
        ENNReal.ofReal (‖u‖ ^ 2) := by
  have hp2 : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  obtain ⟨ψ, htend_w, hae_all⟩ := exists_testFunction_seq_tendsto_w1p_and_trace u
  let tr : Plane2 → ℝ := W1p.hyperplaneTrace hp2 0 u
  let Fk : ℕ → Plane2 × Plane2 → ℝ≥0∞ := fun k z ↦
    ENNReal.ofReal (|ψ k (WithLp.toLp 2 (0, z.1)) -
      ψ k (WithLp.toLp 2 (0, z.2))| ^ 2 / ‖z.1 - z.2‖ ^ 3)
  have hFk_meas : ∀ k, Measurable (Fk k) := fun k ↦ by
    have hg : Continuous fun y : Plane2 ↦ ψ k (WithLp.toLp 2 (0, y)) :=
      (ψ k).continuous.comp
        ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Plane2).symm.continuous.comp
          (continuous_const.prodMk continuous_id))
    exact ((((hg.comp continuous_fst).sub (hg.comp continuous_snd)).abs.pow 2).measurable.div
      ((continuous_fst.sub continuous_snd).norm.pow 3).measurable).ennreal_ofReal
  have hae_prod : ∀ᵐ z : Plane2 × Plane2 ∂(volume.prod volume),
      Tendsto (fun k ↦ Fk k z) atTop
        (𝓝 (ENNReal.ofReal (|tr z.1 - tr z.2| ^ 2 / ‖z.1 - z.2‖ ^ 3))) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae_all,
      Measure.quasiMeasurePreserving_snd.ae hae_all] with z h1 h2
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((((h1.sub h2).abs.pow 2).div_const (‖z.1 - z.2‖ ^ 3)))
  rw [← planeHalfSeminormLint_eq_gagliardoSeminorm_sq, planeHalfSeminormLint]
  have hae_liminf : (fun z : Plane2 × Plane2 ↦
      ENNReal.ofReal (|tr z.1 - tr z.2| ^ 2 / ‖z.1 - z.2‖ ^ 3)) =ᵐ[volume.prod volume]
      fun z ↦ liminf (fun k ↦ Fk k z) atTop :=
    hae_prod.mono fun z hz ↦ hz.liminf_eq.symm
  change ∫⁻ z : Plane2 × Plane2, ENNReal.ofReal (|tr z.1 - tr z.2| ^ 2 / ‖z.1 - z.2‖ ^ 3)
      ∂(volume.prod volume) ≤ 27 * planeSphereMeasure * ENNReal.ofReal (‖u‖ ^ 2)
  rw [lintegral_congr_ae hae_liminf]
  refine (lintegral_liminf_le hFk_meas).trans ?_
  have hbound : ∀ k : ℕ,
      ∫⁻ z, Fk k z ∂(volume.prod volume) ≤
        27 * planeSphereMeasure *
          ENNReal.ofReal (‖W1p.ofTestFunctionₗ volume ⊤ 2 (ψ k)‖ ^ 2) := fun k ↦
    planeHalfSeminormLint_ofTestFunction_le (ψ k)
  have hlim_rhs : Tendsto (fun k ↦ 27 * planeSphereMeasure *
      ENNReal.ofReal (‖W1p.ofTestFunctionₗ volume ⊤ 2 (ψ k)‖ ^ 2)) atTop
      (𝓝 (27 * planeSphereMeasure * ENNReal.ofReal (‖u‖ ^ 2))) := by
    have hnorm : Tendsto (fun k ↦ ‖W1p.ofTestFunctionₗ volume ⊤ 2 (ψ k)‖ ^ 2) atTop
        (𝓝 (‖u‖ ^ 2)) :=
      (htend_w.norm).pow 2
    exact ((ENNReal.continuous_const_mul
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top planeSphereMeasure_lt_top.ne)).tendsto _).comp
      ((ENNReal.continuous_ofReal.tendsto _).comp hnorm)
  rw [← hlim_rhs.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall hbound)

private lemma ennreal_le_of_rpow_two_le {a b : ℝ≥0∞} (h : a ^ (2 : ℝ) ≤ b ^ (2 : ℝ)) : a ≤ b := by
  have hp := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
    ENNReal.rpow_one, ENNReal.rpow_one] at hp
  exact hp

/-- Real-valued $H^{1/2}(\mathbb{R}^2)$ seminorm constant for the hyperplane trace. -/
theorem exists_gagliardoSeminorm_hyperplaneTrace_le :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ u : W1p (volume : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))) ⊤ 2,
        gagliardoSeminorm 2 (1 / 2) 2 univ volume
            (W1p.hyperplaneTrace (ENNReal.ofNat_ne_top (n := 2)) 0 u) ≤
          ENNReal.ofReal (C * ‖u‖) := by
  let C : ℝ := Real.sqrt (27 * planeSphereMeasure.toReal)
  refine ⟨C, Real.sqrt_nonneg _, fun u ↦ ennreal_le_of_rpow_two_le ?_⟩
  have hC_enn : 27 * planeSphereMeasure = ENNReal.ofReal (C ^ 2) := by
    dsimp only [C]
    rw [Real.sq_sqrt (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_toReal planeSphereMeasure_lt_top.ne]
    norm_num
  have hC_rhs : 27 * ((volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere univ) *
      ENNReal.ofReal (‖u‖ ^ 2) = ENNReal.ofReal (C * ‖u‖) ^ (2 : ℝ) := by
    change 27 * planeSphereMeasure * ENNReal.ofReal (‖u‖ ^ 2) = _
    rw [hC_enn, ← ENNReal.ofReal_mul (sq_nonneg C), ← mul_pow,
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
        (by norm_num),
      Real.rpow_two]
  exact (gagliardoHalfSpaceLintegral_hyperplaneTrace_le u).trans_eq hC_rhs

/-! ### Stability of $H^{1/2}(\mathbb{R}^2)$ under bounded globally Lipschitz multipliers -/

private lemma lintegral_Ioi_rpow_neg_two :
    ∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ (-2 : ℝ)) = 1 := by
  have hint : IntegrableOn (fun r : ℝ ↦ r ^ (-2 : ℝ)) (Ioi (1 : ℝ)) volume :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_mem measurableSet_Ioi).mono fun r hr ↦
        Real.rpow_nonneg (zero_lt_one.trans hr).le _),
    integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
  norm_num

/-- **Bounded global Lipschitz multiplier stability on $H^{1/2}(\mathbb{R}^2)$.** If
$|a(x)| \le A_0$ and $|a(x) - a(y)| \le L \|x - y\|$ globally on $\mathbb{R}^2$, then multiplying
any $h \in H^{1/2}(\mathbb{R}^2)$ by $a$ preserves the $H^{1/2}(\mathbb{R}^2)$ Gagliardo seminorm
with an explicit bound in terms of $A_0$, $L$, $[h]_{H^{1/2}}$, and $\|h\|_{L^2}$. -/
theorem gagliardoHalfSpaceLintegral_mul_le {a h : EuclideanSpace ℝ (Fin 2) → ℝ} {A₀ L : ℝ}
    (hL : 0 ≤ L) (ha_bd : ∀ x, |a x| ≤ A₀)
    (ha_lip : ∀ x y, |a x - a y| ≤ L * ‖x - y‖) (hh : AEMeasurable h volume) :
    gagliardoSeminorm 2 (1 / 2) 2 univ volume (fun x ↦ a x * h x) ^ (2 : ℝ) ≤
      ENNReal.ofReal (2 * A₀ ^ 2) * gagliardoSeminorm 2 (1 / 2) 2 univ volume h ^ (2 : ℝ) +
      ENNReal.ofReal (2 * (L ^ 2 + 4 * A₀ ^ 2)) *
        ((volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere univ) *
        ∫⁻ y : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (|h y| ^ 2) := by
  have ha_cont : Continuous a :=
    (LipschitzWith.of_dist_le_mul (K := L.toNNReal) fun x y ↦ by
      rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal L hL]
      exact ha_lip x y).continuous
  -- Kernel estimate: `∫⁻ z, ofReal (|a (y + z) - a y|^2 / ‖z‖^3) ≤ S₁ * ofReal (L^2 + 4 A₀^2)`.
  have hker : ∀ y : Plane2,
      (∫⁻ x : Plane2, ENNReal.ofReal (|a x - a y| ^ 2 / ‖x - y‖ ^ 3)) ≤
        planeSphereMeasure * ENNReal.ofReal (L ^ 2 + 4 * A₀ ^ 2) := by
    intro y
    rw [← lintegral_add_left_eq_self
      (fun x : Plane2 ↦ ENNReal.ofReal (|a x - a y| ^ 2 / ‖x - y‖ ^ 3)) y]
    simp_rw [add_sub_cancel_left]
    let K : ℝ → ℝ≥0∞ := fun r ↦
      if r < 1 then ENNReal.ofReal (L ^ 2 * r⁻¹) else ENNReal.ofReal (4 * A₀ ^ 2 * r ^ (-3 : ℝ))
    have hK_meas : Measurable K :=
      Measurable.ite (measurableSet_lt measurable_id measurable_const)
        (measurable_const.mul measurable_inv).ennreal_ofReal
        (measurable_const.mul (measurable_id.pow_const _)).ennreal_ofReal
    have hpt_z : ∀ᵐ z : Plane2,
        ENNReal.ofReal (|a (y + z) - a y| ^ 2 / ‖z‖ ^ 3) ≤ K ‖z‖ := by
      have hne0 : ∀ᵐ z : Plane2, z ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [hne0] with z hz
      have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
      dsimp only [K]
      split_ifs with hlt
      · refine ENNReal.ofReal_le_ofReal ?_
        have h1 : |a (y + z) - a y| ^ 2 ≤ (L * ‖z‖) ^ 2 := by
          refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
          simpa using ha_lip (y + z) y
        calc |a (y + z) - a y| ^ 2 / ‖z‖ ^ 3
            ≤ (L * ‖z‖) ^ 2 / ‖z‖ ^ 3 := div_le_div_of_nonneg_right h1 (by positivity)
          _ = L ^ 2 * ‖z‖⁻¹ := by field_simp [hr.ne']
      · refine ENNReal.ofReal_le_ofReal ?_
        have h1 : |a (y + z) - a y| ≤ 2 * A₀ := by
          calc |a (y + z) - a y| ≤ |a (y + z)| + |a y| := abs_sub _ _
            _ ≤ A₀ + A₀ := add_le_add (ha_bd _) (ha_bd _)
            _ = 2 * A₀ := by ring
        have h2 : |a (y + z) - a y| ^ 2 ≤ 4 * A₀ ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg _) h1 2; linarith
        calc |a (y + z) - a y| ^ 2 / ‖z‖ ^ 3
            ≤ 4 * A₀ ^ 2 / ‖z‖ ^ 3 := div_le_div_of_nonneg_right h2 (by positivity)
          _ = 4 * A₀ ^ 2 * ‖z‖ ^ (-3 : ℝ) := by
              rw [Real.rpow_neg hr.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
                Real.rpow_natCast, div_eq_mul_inv]
    refine (lintegral_mono_ae hpt_z).trans ?_
    rw [lintegral_eq_lintegral_toSphere_lintegral_Ioi (f := fun z : Plane2 ↦ K ‖z‖)
      (hK_meas.comp continuous_norm.measurable)]
    have hfin : Module.finrank ℝ Plane2 - 1 = 1 := by simp [Plane2]
    simp_rw [hfin, pow_one]
    have hconst : ∀ u : sphere (0 : Plane2) 1,
        (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * K ‖r • (u : Plane2)‖) =
          ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * K r := fun u ↦
      setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by
        rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hr.le]
    simp_rw [hconst, lintegral_const, planeSphereMeasure, mul_comm]
    have hmain : (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * K r) ≤
        ENNReal.ofReal (L ^ 2 + 4 * A₀ ^ 2) := by
      have hsplit : (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * K r) ≤
          (∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (L ^ 2)) +
            ∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (4 * A₀ ^ 2) * ENNReal.ofReal (r ^ (-2 : ℝ)) := by
        have hsub : Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 ∪ {1} ∪ Ioi (1 : ℝ) := by
          ext r; simp only [mem_Ioi, mem_union, mem_Ioo, mem_singleton_iff]
          constructor
          · intro hr
            rcases lt_trichotomy r 1 with h | rfl | h
            · exact Or.inl (Or.inl ⟨hr, h⟩)
            · exact Or.inl (Or.inr rfl)
            · exact Or.inr h
          · rintro ((⟨hr, _⟩ | rfl) | hr) <;> linarith
        rw [hsub]
        refine (lintegral_union_le _ _ _).trans ?_
        refine add_le_add ?_ ?_
        · refine (lintegral_union_le _ _ _).trans ?_
          rw [Measure.restrict_singleton, Real.volume_singleton, zero_smul, lintegral_zero_measure,
            add_zero]
          refine setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall fun r hr ↦ ?_)
          dsimp only [K]
          simp only [hr.2, ↓reduceIte]
          rw [← ENNReal.ofReal_mul hr.1.le,
            show r * (L ^ 2 * r⁻¹) = L ^ 2 by field_simp [hr.1.ne']]
        · refine setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall fun r hr ↦ ?_)
          have hnot : ¬ (r < 1) := not_lt.mpr hr.le
          have hr0 : 0 < r := zero_lt_one.trans hr
          dsimp only [K]
          simp only [hnot, ↓reduceIte]
          rw [← ENNReal.ofReal_mul hr0.le, ← ENNReal.ofReal_mul (by positivity)]
          refine le_of_eq (congrArg ENNReal.ofReal ?_)
          have hp : r * r ^ (-3 : ℝ) = r ^ (-2 : ℝ) := by
            conv_lhs => arg 1; rw [← Real.rpow_one r]
            rw [← Real.rpow_add hr0]; norm_num
          calc r * (4 * A₀ ^ 2 * r ^ (-3 : ℝ))
              = 4 * A₀ ^ 2 * (r * r ^ (-3 : ℝ)) := by ring
            _ = 4 * A₀ ^ 2 * r ^ (-2 : ℝ) := by rw [hp]
      refine hsplit.trans_eq ?_
      have hmp : Measurable fun r : ℝ ↦ ENNReal.ofReal (r ^ (-2 : ℝ)) :=
        (measurable_id.pow_const (-2 : ℝ)).ennreal_ofReal
      rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one,
        lintegral_const_mul _ hmp,
        lintegral_Ioi_rpow_neg_two, mul_one, ← ENNReal.ofReal_add (sq_nonneg _) (by positivity)]
    have hmain' : (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * K r) ≤
        ENNReal.ofReal (L ^ 2 + A₀ ^ 2 * 4) :=
      hmain.trans_eq (congrArg ENNReal.ofReal (by ring))
    gcongr
  -- Combine the two terms of `a x * h x - a y * h y = a x * (h x - h y) + (a x - a y) * h y`.
  rw [← planeHalfSeminormLint_eq_gagliardoSeminorm_sq,
    ← planeHalfSeminormLint_eq_gagliardoSeminorm_sq,
    planeHalfSeminormLint, planeHalfSeminormLint]
  have hpt_pair : ∀ z : Plane2 × Plane2,
      ENNReal.ofReal (|a z.1 * h z.1 - a z.2 * h z.2| ^ 2 / ‖z.1 - z.2‖ ^ 3) ≤
        ENNReal.ofReal (2 * A₀ ^ 2) * ENNReal.ofReal (|h z.1 - h z.2| ^ 2 / ‖z.1 - z.2‖ ^ 3) +
        ENNReal.ofReal 2 *
          (ENNReal.ofReal (|a z.1 - a z.2| ^ 2 / ‖z.1 - z.2‖ ^ 3) *
            ENNReal.ofReal (|h z.2| ^ 2)) := by
    intro ⟨x, y⟩
    have halg : |a x * h x - a y * h y| ^ 2 ≤
        2 * A₀ ^ 2 * |h x - h y| ^ 2 + 2 * (|a x - a y| ^ 2 * |h y| ^ 2) := by
      have hid : a x * h x - a y * h y = a x * (h x - h y) + (a x - a y) * h y := by ring
      have h2 : (a x * (h x - h y) + (a x - a y) * h y) ^ 2 ≤
          2 * (a x * (h x - h y)) ^ 2 + 2 * ((a x - a y) * h y) ^ 2 := by
        nlinarith [sq_nonneg (a x * (h x - h y) - (a x - a y) * h y)]
      have hax : (a x) ^ 2 ≤ A₀ ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (ha_bd x) 2
      rw [sq_abs, sq_abs, sq_abs, sq_abs, hid]
      calc (a x * (h x - h y) + (a x - a y) * h y) ^ 2
          ≤ 2 * (a x ^ 2 * (h x - h y) ^ 2) + 2 * ((a x - a y) ^ 2 * h y ^ 2) := by
            have : (a x * (h x - h y)) ^ 2 = a x ^ 2 * (h x - h y) ^ 2 := by ring
            have : ((a x - a y) * h y) ^ 2 = (a x - a y) ^ 2 * h y ^ 2 := by ring
            linarith
        _ ≤ 2 * A₀ ^ 2 * (h x - h y) ^ 2 + 2 * ((a x - a y) ^ 2 * h y ^ 2) := by
            have := mul_le_mul_of_nonneg_right hax (sq_nonneg (h x - h y))
            linarith
    have hdiv : |a x * h x - a y * h y| ^ 2 / ‖x - y‖ ^ 3 ≤
        (2 * A₀ ^ 2) * (|h x - h y| ^ 2 / ‖x - y‖ ^ 3) +
        2 * ((|a x - a y| ^ 2 / ‖x - y‖ ^ 3) * |h y| ^ 2) := by
      have h := div_le_div_of_nonneg_right halg (pow_nonneg (norm_nonneg (x - y)) 3)
      rw [add_div, mul_div_assoc, mul_div_assoc, mul_div_right_comm] at h
      exact h
    calc ENNReal.ofReal (|a x * h x - a y * h y| ^ 2 / ‖x - y‖ ^ 3)
        ≤ ENNReal.ofReal ((2 * A₀ ^ 2) * (|h x - h y| ^ 2 / ‖x - y‖ ^ 3) +
            2 * ((|a x - a y| ^ 2 / ‖x - y‖ ^ 3) * |h y| ^ 2)) :=
          ENNReal.ofReal_le_ofReal hdiv
      _ = ENNReal.ofReal (2 * A₀ ^ 2) * ENNReal.ofReal (|h x - h y| ^ 2 / ‖x - y‖ ^ 3) +
            ENNReal.ofReal 2 *
              (ENNReal.ofReal (|a x - a y| ^ 2 / ‖x - y‖ ^ 3) * ENNReal.ofReal (|h y| ^ 2)) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (p := 2 * A₀ ^ 2) (by positivity),
            ENNReal.ofReal_mul (p := 2) (q := |a x - a y| ^ 2 / ‖x - y‖ ^ 3 * |h y| ^ 2)
              (by norm_num),
            ENNReal.ofReal_mul (p := |a x - a y| ^ 2 / ‖x - y‖ ^ 3) (by positivity)]
  have hm1 : AEMeasurable (fun z : Plane2 × Plane2 ↦
      ENNReal.ofReal (|h z.1 - h z.2| ^ 2 / ‖z.1 - z.2‖ ^ 3)) (volume.prod volume) := by
    have hsub : AEMeasurable (fun z : Plane2 × Plane2 ↦ h z.1 - h z.2) (volume.prod volume) :=
      (hh.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).sub
        (hh.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    have hden : Measurable fun z : Plane2 × Plane2 ↦ ‖z.1 - z.2‖ ^ 3 :=
      (continuous_fst.sub continuous_snd).norm.pow 3 |>.measurable
    exact (((continuous_abs.measurable.comp_aemeasurable hsub).pow_const 2).div
      hden.aemeasurable).ennreal_ofReal
  have hm2 : AEMeasurable (fun z : Plane2 × Plane2 ↦
      ENNReal.ofReal (|a z.1 - a z.2| ^ 2 / ‖z.1 - z.2‖ ^ 3) * ENNReal.ofReal (|h z.2| ^ 2))
      (volume.prod volume) := by
    have hker_m : Measurable fun z : Plane2 × Plane2 ↦
        ENNReal.ofReal (|a z.1 - a z.2| ^ 2 / ‖z.1 - z.2‖ ^ 3) :=
      ((((ha_cont.comp continuous_fst).sub (ha_cont.comp continuous_snd)).abs.pow 2).measurable.div
        (((continuous_fst.sub continuous_snd).norm.pow 3).measurable)).ennreal_ofReal
    have hh2 : AEMeasurable (fun z : Plane2 × Plane2 ↦ ENNReal.ofReal (|h z.2| ^ 2))
        (volume.prod volume) :=
      ((continuous_abs.measurable.comp_aemeasurable
        (hh.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)).pow_const
          2).ennreal_ofReal
    exact hker_m.aemeasurable.mul hh2
  calc ∫⁻ z : Plane2 × Plane2,
        ENNReal.ofReal (|a z.1 * h z.1 - a z.2 * h z.2| ^ 2 / ‖z.1 - z.2‖ ^ 3)
        ∂(volume.prod volume)
      ≤ ∫⁻ z : Plane2 × Plane2,
          (ENNReal.ofReal (2 * A₀ ^ 2) * ENNReal.ofReal (|h z.1 - h z.2| ^ 2 / ‖z.1 - z.2‖ ^ 3) +
            ENNReal.ofReal 2 *
              (ENNReal.ofReal (|a z.1 - a z.2| ^ 2 / ‖z.1 - z.2‖ ^ 3) *
                ENNReal.ofReal (|h z.2| ^ 2))) ∂(volume.prod volume) :=
        lintegral_mono hpt_pair
    _ = ENNReal.ofReal (2 * A₀ ^ 2) *
          (∫⁻ z : Plane2 × Plane2, ENNReal.ofReal (|h z.1 - h z.2| ^ 2 / ‖z.1 - z.2‖ ^ 3)
            ∂(volume.prod volume)) +
        ENNReal.ofReal 2 *
          ∫⁻ z : Plane2 × Plane2,
            ENNReal.ofReal (|a z.1 - a z.2| ^ 2 / ‖z.1 - z.2‖ ^ 3) *
              ENNReal.ofReal (|h z.2| ^ 2) ∂(volume.prod volume) := by
        rw [lintegral_add_left' (hm1.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (2 * A₀ ^ 2) *
          (∫⁻ z : Plane2 × Plane2, ENNReal.ofReal (|h z.1 - h z.2| ^ 2 / ‖z.1 - z.2‖ ^ 3)
            ∂(volume.prod volume)) +
        ENNReal.ofReal (2 * (L ^ 2 + 4 * A₀ ^ 2)) * planeSphereMeasure *
          ∫⁻ y : Plane2, ENNReal.ofReal (|h y| ^ 2) := by
        refine add_le_add le_rfl ?_
        rw [lintegral_prod_symm _ hm2]
        have hstep : (∫⁻ y : Plane2, ∫⁻ x : Plane2,
            ENNReal.ofReal (|a x - a y| ^ 2 / ‖x - y‖ ^ 3) * ENNReal.ofReal (|h y| ^ 2)) ≤
            ∫⁻ y : Plane2,
              planeSphereMeasure * ENNReal.ofReal (L ^ 2 + 4 * A₀ ^ 2) *
                ENNReal.ofReal (|h y| ^ 2) := by
          refine lintegral_mono fun y ↦ ?_
          have hmk : Measurable fun x : Plane2 ↦
              ENNReal.ofReal (|a x - a y| ^ 2 / ‖x - y‖ ^ 3) :=
            ((((ha_cont.sub continuous_const).abs.pow 2).measurable.div
              ((continuous_id.sub continuous_const).norm.pow 3).measurable)).ennreal_ofReal
          rw [lintegral_mul_const _ hmk]
          have hy := hker y; gcongr
        calc ENNReal.ofReal 2 * (∫⁻ y : Plane2, ∫⁻ x : Plane2,
              ENNReal.ofReal (|a x - a y| ^ 2 / ‖x - y‖ ^ 3) * ENNReal.ofReal (|h y| ^ 2))
            ≤ ENNReal.ofReal 2 * (∫⁻ y : Plane2,
                planeSphereMeasure * ENNReal.ofReal (L ^ 2 + 4 * A₀ ^ 2) *
                  ENNReal.ofReal (|h y| ^ 2)) := by gcongr
          _ = ENNReal.ofReal 2 * (planeSphereMeasure * ENNReal.ofReal (L ^ 2 + 4 * A₀ ^ 2) *
                ∫⁻ y : Plane2, ENNReal.ofReal (|h y| ^ 2)) := by
              rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top planeSphereMeasure_lt_top.ne
                ENNReal.ofReal_ne_top)]
          _ = ENNReal.ofReal (2 * (L ^ 2 + 4 * A₀ ^ 2)) * planeSphereMeasure *
                ∫⁻ y : Plane2, ENNReal.ofReal (|h y| ^ 2) := by
              rw [ENNReal.ofReal_mul (by norm_num)]
              ring

end MeasureTheory

end
