module

public import PaperLib.Analysis.PDE.PeriodicNavierStokes2D.Operators
public import PaperLib.Analysis.Sobolev.PeriodicBox.Ladyzhenskaya

import Mathlib.Algebra.QuadraticDiscriminant

/-!
# 2D Periodic Convection, Enstrophy Orthogonality, and Weak Dual Form

Nonlinear convective operators, sharp Ladyzhenskaya product bounds, trilinear skew-symmetry,
two-dimensional enstrophy orthogonality, `H⁻¹`--`H¹` duality pairing, weak convective dual
operator, and an explicit non-degenerate solenoidal witness on an arbitrary periodic rectangular
box `Ω = ∏_{j=0}^1 (0, L_j)` (`L : Fin 2 → ℝ`, `∀ j, 0 < L j`). Built on
`PeriodicNavierStokes2D.Operators` and `PeriodicBox.Ladyzhenskaya`. All results are proved under
standard Lean axioms.

## Main declarations

* Sharp `L²`--`H¹` Ladyzhenskaya product bounds: `norm_sq_mulH1ToL2_le_l2_h1`,
  `norm_mulH1ToL2_le_l2_h1`.
* 2D convective operator and weak trilinear form: `vecConvect2D`, `norm_vecConvect2D_le`,
  `continuous_vecConvect2D`, `weakConvectForm2D`, `abs_weakConvectForm2D_le_grad`,
  `abs_weakConvectForm2D_le`, `weakConvectForm2D_eq_re_inner_vecConvect2D`.
* Energy skew-symmetry and 2D enstrophy orthogonality: `re_inner_vecConvect2D_self`,
  `weakConvectForm2D_self`, `weakConvectForm2D_skew`,
  `re_inner_vecConvect2D_negLaplacian_eq_zero`.
* `H⁻¹`--`H¹` duality pairing and weak convective dual operator: `dualPairH1`,
  `dualPairH1_inclusionVec_left`, `norm_dualPairH1_le`, `weakConvectDual2D`,
  `norm_weakConvectDual2D_le`, `re_dualPairH1_weakConvectDual2D`.
* Non-degenerate solenoidal witness: `solenoidalWitness2D`, `solenoidalWitness2D_ne_zero`,
  `isSolenoidal2D_solenoidalWitness2D`, `lerayProj2D_solenoidalWitness2D`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Topology PeriodicBox PaperLib.PeriodicBox
open scoped InnerProductSpace

namespace PeriodicNavierStokes2D

/-! ### 1. Sharp 2D Ladyzhenskaya Bound, Convection, Weak Form, and Enstrophy Orthogonality -/

section Convection
variable (L : Fin 2 → ℝ) (hL : ∀ j, 0 < L j)

private lemma boxDomain_cauchy_schwarz_sq (a b : Fin 2 → ℝ) (hab : ∀ j, a j < b j)
    {f g : (Fin 2 → ℝ) → ℂ} (hf : Continuous f) (hg : Continuous g) :
    ∫ x in boxDomain a b, ‖f x * g x‖ ^ 2 ≤
      Real.sqrt ((∫ x in boxDomain a b, ‖f x‖ ^ 4) * (∫ x in boxDomain a b, ‖g x‖ ^ 4)) := by
  have : IsFiniteMeasure (volume.restrict (boxDomain a b)) := isFiniteMeasure_boxDomain hab
  let μ := volume.restrict (boxDomain a b)
  let A : ℝ := ∫ x, ‖f x‖ ^ 4 ∂μ; let B : ℝ := ∫ x, ‖g x‖ ^ 4 ∂μ
  let C : ℝ := ∫ x, ‖f x * g x‖ ^ 2 ∂μ
  have hcomp : IsCompact (Set.univ.pi fun j : Fin 2 ↦ Set.Icc (a j) (b j)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : boxDomain a b ⊆ Set.univ.pi fun j : Fin 2 ↦ Set.Icc (a j) (b j) :=
    fun _ hx j _ ↦ ⟨(mem_boxDomain.1 hx j).1.le, (mem_boxDomain.1 hx j).2.le⟩
  have hf4 : Integrable (fun x ↦ ‖f x‖ ^ 4) μ :=
    ((hf.norm.pow 4).continuousOn.integrableOn_compact hcomp).mono_set hsub
  have hg4 : Integrable (fun x ↦ ‖g x‖ ^ 4) μ :=
    ((hg.norm.pow 4).continuousOn.integrableOn_compact hcomp).mono_set hsub
  have hfg2 : Integrable (fun x ↦ ‖f x * g x‖ ^ 2) μ :=
    (((hf.mul hg).norm.pow 2).continuousOn.integrableOn_compact hcomp).mono_set hsub
  have hdisc : discrim A (-2 * C) B ≤ 0 := discrim_le_zero fun t ↦ by
    have hnn : 0 ≤ ∫ x, (t * ‖f x‖ ^ 2 - ‖g x‖ ^ 2) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : (fun x ↦ (t * ‖f x‖ ^ 2 - ‖g x‖ ^ 2) ^ 2) =
        fun x ↦ (t ^ 2 * ‖f x‖ ^ 4 + (-2 * t) * ‖f x * g x‖ ^ 2) + ‖g x‖ ^ 4 := by
      ext x; rw [norm_mul]; ring
    have hi1 : Integrable (fun x ↦ t ^ 2 * ‖f x‖ ^ 4 + (-2 * t) * ‖f x * g x‖ ^ 2) μ :=
      (hf4.const_mul _).add (hfg2.const_mul _)
    have hlin : ∫ x, (t * ‖f x‖ ^ 2 - ‖g x‖ ^ 2) ^ 2 ∂μ = t ^ 2 * A + (-2 * t) * C + B := by
      rw [hexp, integral_add hi1 hg4, integral_add (hf4.const_mul _) (hfg2.const_mul _),
        integral_const_mul, integral_const_mul]
    linarith
  exact Real.le_sqrt_of_sq_le (by rw [discrim] at hdisc; linarith)

private lemma norm_sq_mulH1ToL2_le_l2_h1_box (a b : Fin 2 → ℝ) (hab : ∀ j, a j < b j)
    (hba : ∀ j, 0 < b j - a j) (u v : PeriodicBoxSobolev (fun j ↦ b j - a j) 1) :
    ‖mulH1ToL2 (fun j ↦ b j - a j) hba u v‖ ^ 2 ≤
      ladyzhenskayaConst (fun j ↦ b j - a j) ^ 2 *
        (‖inclusion (by norm_num : (0 : ℝ) ≤ 1) u‖ * ‖u‖) *
        (‖inclusion (by norm_num : (0 : ℝ) ≤ 1) v‖ * ‖v‖) := by
  have hs2 : (2 : ℝ) / 2 < 2 := by norm_num
  refine le_of_tendsto ((tendsto_proj_mul_mulH1ToL2 _ hba u v).norm.pow 2)
    (Filter.Eventually.of_forall fun N ↦ ?_)
  let w := inclusion (nonneg_of_div_two_lt hs2)
    (mul hs2 (projLift (fun j ↦ b j - a j) 1 2 N u) (projLift (fun j ↦ b j - a j) 1 2 N v))
  have hw_eq : ‖w‖ ^ 2 = ∫ x in boxDomain a b,
      ‖eval a b (projLift (fun j ↦ b j - a j) 1 2 N u) x *
        eval a b (projLift (fun j ↦ b j - a j) 1 2 N v) x‖ ^ 2 := by
    have hL2 : ‖toL2 a b hab w‖ ^ 2 = ∫ x in boxDomain a b, ‖(toL2 a b hab w) x‖ ^ 2 := by
      have h1 : ((‖toL2 a b hab w‖ ^ 2 : ℝ) : ℂ) = ⟪toL2 a b hab w, toL2 a b hab w⟫_ℂ := by
        rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
      have h2 : ⟪toL2 a b hab w, toL2 a b hab w⟫_ℂ =
          ((∫ x in boxDomain a b, ‖(toL2 a b hab w) x‖ ^ 2 : ℝ) : ℂ) := by
        rw [L2.inner_def, ← Complex.ofRealCLM_apply,
          ← Complex.ofRealCLM.integral_comp_comm (Lp.memLp (toL2 a b hab w)).norm.integrable_sq]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        simp only [Complex.ofRealCLM_apply, inner_self_eq_norm_sq_to_K]; norm_cast
      exact Complex.ofReal_injective (h1.trans h2)
    rw [← norm_toL2 a b hab w, hL2]
    refine integral_congr_ae ?_
    filter_upwards [toL2_inclusion_ae_eq_eval a b hab hs2 _] with x hx; rw [hx, eval_mul a b hs2]
  have hbound (z : PeriodicBoxSobolev (fun j ↦ b j - a j) 1) :
      ∫ x in boxDomain a b, ‖eval a b (projLift (fun j ↦ b j - a j) 1 2 N z) x‖ ^ 4 ≤
        ladyzhenskayaConst (fun j ↦ b j - a j) ^ 2 *
          ‖inclusion (by norm_num : (0 : ℝ) ≤ 1) z‖ ^ 2 * ‖z‖ ^ 2 := by
    refine (integral_norm_pow_four_eval_projLift_le_l2_h1 a b hab N z).trans ?_
    have hp0 : ‖inclusion (by norm_num : (0 : ℝ) ≤ 1) (proj (fun j ↦ b j - a j) 1 N z)‖ ≤
        ‖inclusion (by norm_num : (0 : ℝ) ≤ 1) z‖ := by
      rw [proj_comm_inclusion]; exact norm_proj_le ..
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hp0 2)
      (sq_nonneg _)) (pow_le_pow_left₀ (norm_nonneg _) (norm_proj_le ..) 2) (sq_nonneg _)
      (by positivity)
  rw [hw_eq]
  refine (boxDomain_cauchy_schwarz_sq a b hab (continuous_eval a b hs2 _)
    (continuous_eval a b hs2 _)).trans ?_
  have hprod := (mul_le_mul (hbound u) (hbound v)
    (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 4) (by positivity)).trans_eq
    (show _ = (ladyzhenskayaConst (fun j ↦ b j - a j) ^ 2 *
      (‖inclusion (by norm_num : (0 : ℝ) ≤ 1) u‖ * ‖u‖) *
      (‖inclusion (by norm_num : (0 : ℝ) ≤ 1) v‖ * ‖v‖)) ^ 2 by ring)
  exact (Real.sqrt_le_sqrt hprod).trans_eq (Real.sqrt_sq (by positivity))

/-- **Sharp 2D `L²`--`H¹` Ladyzhenskaya product bound (squared form)**. -/
theorem norm_sq_mulH1ToL2_le_l2_h1 (a b : PeriodicBoxSobolev L 1) :
    ‖mulH1ToL2 L hL a b‖ ^ 2 ≤ ladyzhenskayaConst L ^ 2 *
      (‖inclusion (by norm_num : (0 : ℝ) ≤ 1) a‖ * ‖a‖) *
      (‖inclusion (by norm_num : (0 : ℝ) ≤ 1) b‖ * ‖b‖) := by
  have haux : ∀ (L' : Fin 2 → ℝ) (hL' : ∀ j, 0 < L' j) (u v : PeriodicBoxSobolev L' 1),
      L' = (fun j ↦ L j - (0 : Fin 2 → ℝ) j) →
      ‖mulH1ToL2 L' hL' u v‖ ^ 2 ≤ ladyzhenskayaConst L' ^ 2 *
        (‖inclusion (by norm_num : (0 : ℝ) ≤ 1) u‖ * ‖u‖) *
        (‖inclusion (by norm_num : (0 : ℝ) ≤ 1) v‖ * ‖v‖) := by
    rintro _ hL' u v rfl
    exact norm_sq_mulH1ToL2_le_l2_h1_box 0 L (fun j ↦ by simpa using hL j) hL' u v
  exact haux L hL a b (funext fun j ↦ (sub_zero (L j)).symm)

/-- **Sharp 2D `L²`--`H¹` Ladyzhenskaya product bound**. -/
theorem norm_mulH1ToL2_le_l2_h1 (a b : PeriodicBoxSobolev L 1) :
    ‖mulH1ToL2 L hL a b‖ ≤ ladyzhenskayaConst L *
      Real.sqrt (‖inclusion (by norm_num : (0 : ℝ) ≤ 1) a‖ * ‖a‖) *
      Real.sqrt (‖inclusion (by norm_num : (0 : ℝ) ≤ 1) b‖ * ‖b‖) := by
  have := ladyzhenskayaConst_nonneg L
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  exact (norm_sq_mulH1ToL2_le_l2_h1 L hL a b).trans_eq (by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)])

private lemma sum_mulH1ToL2_norm_sq_le (u v : PeriodicVecField2D L 1) :
    ∑ i : Fin 2, ∑ j : Fin 2, ‖mulH1ToL2 L hL (u j) (v i)‖ ^ 2 ≤
      ladyzhenskayaConst L ^ 2 *
        (‖inclusionVec2D (by norm_num : (0 : ℝ) ≤ 1) u‖ * ‖u‖) *
        (‖inclusionVec2D (by norm_num : (0 : ℝ) ≤ 1) v‖ * ‖v‖) := by
  have hpair (w : PeriodicVecField2D L 1) :
      ‖inclusion (by norm_num : (0 : ℝ) ≤ 1) (w 0)‖ * ‖w 0‖ +
        ‖inclusion (by norm_num : (0 : ℝ) ≤ 1) (w 1)‖ * ‖w 1‖ ≤
      ‖inclusionVec2D (by norm_num : (0 : ℝ) ≤ 1) w‖ * ‖w‖ := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [inclusionVec2D_apply]
    nlinarith [sq_nonneg (‖inclusion (by norm_num : (0 : ℝ) ≤ 1) (w 0)‖ * ‖w 1‖ -
      ‖inclusion (by norm_num : (0 : ℝ) ≤ 1) (w 1)‖ * ‖w 0‖)]
  have h1 : ∑ i : Fin 2, ∑ j : Fin 2, ‖mulH1ToL2 L hL (u j) (v i)‖ ^ 2 ≤
      ladyzhenskayaConst L ^ 2 *
        (‖inclusion (by norm_num : (0 : ℝ) ≤ 1) (u 0)‖ * ‖u 0‖ +
          ‖inclusion (by norm_num : (0 : ℝ) ≤ 1) (u 1)‖ * ‖u 1‖) *
        (‖inclusion (by norm_num : (0 : ℝ) ≤ 1) (v 0)‖ * ‖v 0‖ +
          ‖inclusion (by norm_num : (0 : ℝ) ≤ 1) (v 1)‖ * ‖v 1‖) := by
    simp only [Fin.sum_univ_two]
    linarith [norm_sq_mulH1ToL2_le_l2_h1 L hL (u 0) (v 0),
      norm_sq_mulH1ToL2_le_l2_h1 L hL (u 1) (v 0),
      norm_sq_mulH1ToL2_le_l2_h1 L hL (u 0) (v 1),
      norm_sq_mulH1ToL2_le_l2_h1 L hL (u 1) (v 1)]
  exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left (hpair u) (sq_nonneg _)) (hpair v)
    (by positivity) (by positivity))

/-- 2D vector convective operator `(u · ∇) v : H¹(Ω)² × H²(Ω)² → L²(Ω)²`. -/
def vecConvect2D (u : PeriodicVecField2D L 1) (v : PeriodicVecField2D L 2) :
    PeriodicVecField2D L 0 :=
  WithLp.toLp 2 fun i ↦ ∑ j : Fin 2,
    mulH1ToL2 L hL (u j) (partialDeriv2D L j 1 (inclusion (by norm_num : (1 : ℝ) + 1 ≤ 2) (v i)))

theorem vecConvect2D_def (u : PeriodicVecField2D L 1) (v : PeriodicVecField2D L 2) :
    vecConvect2D L hL u v = WithLp.toLp 2 fun i ↦ ∑ j : Fin 2, mulH1ToL2 L hL (u j)
      (partialDeriv2D L j 1 (inclusion (by norm_num : (1 : ℝ) + 1 ≤ 2) (v i))) := by rfl

@[simp] theorem vecConvect2D_apply (u : PeriodicVecField2D L 1) (v : PeriodicVecField2D L 2)
    (i : Fin 2) : vecConvect2D L hL u v i = ∑ j : Fin 2, mulH1ToL2 L hL (u j)
      (partialDeriv2D L j 1 (inclusion (by norm_num : (1 : ℝ) + 1 ≤ 2) (v i))) := by rfl

@[grind =] theorem vecConvect2D_coeff (u : PeriodicVecField2D L 1)
    (v : PeriodicVecField2D L 2) (i : Fin 2) (k : Fin 2 → ℤ) :
    ((vecConvect2D L hL u v) i).coeff k = ∑ j : Fin 2, ∑' m : Fin 2 → ℤ,
      (u j).coeff m * (Complex.I * (freq L (k - m) j : ℂ) * (v i).coeff (k - m)) := by
  simp only [vecConvect2D_apply, sum_coeff, mulH1ToL2_coeff, partialDeriv2D_coeff, inclusion_coeff]

@[simp] theorem vecConvect2D_zero_left (v : PeriodicVecField2D L 2) :
    vecConvect2D L hL 0 v = 0 := vecField2D_ext fun _ _ ↦ by simp [vecConvect2D_apply]

@[simp] theorem vecConvect2D_zero_right (u : PeriodicVecField2D L 1) :
    vecConvect2D L hL u 0 = 0 := vecField2D_ext fun _ _ ↦ by simp [vecConvect2D_apply]

theorem vecConvect2D_add_left (u₁ u₂ : PeriodicVecField2D L 1) (v : PeriodicVecField2D L 2) :
    vecConvect2D L hL (u₁ + u₂) v = vecConvect2D L hL u₁ v + vecConvect2D L hL u₂ v :=
  vecField2D_ext fun _ _ ↦ by
    simp only [PiLp.add_apply, vecConvect2D_apply, map_add, add_apply, Finset.sum_add_distrib]

theorem vecConvect2D_add_right (u : PeriodicVecField2D L 1) (v₁ v₂ : PeriodicVecField2D L 2) :
    vecConvect2D L hL u (v₁ + v₂) = vecConvect2D L hL u v₁ + vecConvect2D L hL u v₂ :=
  vecField2D_ext fun _ _ ↦ by
    simp only [PiLp.add_apply, vecConvect2D_apply, map_add, Finset.sum_add_distrib]

theorem vecConvect2D_sub_left (u₁ u₂ : PeriodicVecField2D L 1) (v : PeriodicVecField2D L 2) :
    vecConvect2D L hL (u₁ - u₂) v = vecConvect2D L hL u₁ v - vecConvect2D L hL u₂ v :=
  vecField2D_ext fun _ _ ↦ by
    simp only [PiLp.sub_apply, vecConvect2D_apply, map_sub, sub_apply, Finset.sum_sub_distrib]

theorem vecConvect2D_sub_right (u : PeriodicVecField2D L 1) (v₁ v₂ : PeriodicVecField2D L 2) :
    vecConvect2D L hL u (v₁ - v₂) = vecConvect2D L hL u v₁ - vecConvect2D L hL u v₂ :=
  vecField2D_ext fun _ _ ↦ by
    simp only [PiLp.sub_apply, vecConvect2D_apply, map_sub, Finset.sum_sub_distrib]

theorem vecConvect2D_smul_left (c : ℂ) (u : PeriodicVecField2D L 1) (v : PeriodicVecField2D L 2) :
    vecConvect2D L hL (c • u) v = c • vecConvect2D L hL u v :=
  vecField2D_ext fun _ _ ↦ by
    simp only [PiLp.smul_apply, vecConvect2D_apply, map_smul, smul_apply, Finset.smul_sum]

theorem vecConvect2D_smul_right (c : ℂ) (u : PeriodicVecField2D L 1) (v : PeriodicVecField2D L 2) :
    vecConvect2D L hL u (c • v) = c • vecConvect2D L hL u v :=
  vecField2D_ext fun _ _ ↦ by
    simp only [PiLp.smul_apply, vecConvect2D_apply, map_smul, Finset.smul_sum]

theorem isRealVec_vecConvect2D {u : PeriodicVecField2D L 1} {v : PeriodicVecField2D L 2}
    (hu : IsRealVec2D u) (hv : IsRealVec2D v) : IsRealVec2D (vecConvect2D L hL u v) :=
  (isRealVec2D_iff_conj _).2 fun i ↦ by
    have hu' := (isRealVec2D_iff_conj _).1 hu
    have hv' := (isRealVec2D_iff_conj _).1 hv
    have hvi : conj (inclusion (by norm_num : (1 : ℝ) + 1 ≤ 2) (v i)) =
        inclusion (by norm_num : (1 : ℝ) + 1 ≤ 2) (v i) := by
      ext k; simpa [conj_coeff] using congrArg (fun f : PeriodicBoxSobolev L 2 ↦ f.coeff k) (hv' i)
    rw [vecConvect2D_apply, Fin.sum_univ_two, conj_add, conj_mulH1ToL2, conj_mulH1ToL2,
      hu' 0, hu' 1, conj_partialDeriv2D, conj_partialDeriv2D, hvi]

/-- Bilinear `L²` norm bound `‖(u · ∇) v‖_{L²} ≤ C_L(L) ‖u‖_{H¹} ‖v‖_{H²}`. -/
theorem norm_vecConvect2D_le (u : PeriodicVecField2D L 1) (v : PeriodicVecField2D L 2) :
    ‖vecConvect2D L hL u v‖ ≤ ladyzhenskayaConst L * ‖u‖ * ‖v‖ := by
  have hC := ladyzhenskayaConst_nonneg L
  have hdv (f : PeriodicBoxSobolev L 2) :
      ‖partialDeriv2D L 0 1 (inclusion (by norm_num : (1 : ℝ) + 1 ≤ 2) f)‖ ^ 2 +
        ‖partialDeriv2D L 1 1 (inclusion (by norm_num : (1 : ℝ) + 1 ≤ 2) f)‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    refine hasSum_le (fun k ↦ ?_) ((hasSum_norm_sq _).add (hasSum_norm_sq _)) (hasSum_norm_sq f)
    simp only [Real.rpow_one, Real.rpow_two, partialDeriv2D_coeff, inclusion_coeff, norm_mul,
      Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have hfreq : freq L k 0 ^ 2 + freq L k 1 ^ 2 = freqSq L k := by
      rw [freqSq_def, Fin.sum_univ_two]
    have hnn : 0 ≤ boxVol L * ‖f.coeff k‖ ^ 2 := mul_nonneg (boxVol_pos L).le (sq_nonneg _)
    nlinarith [freqSq_nonneg L k, mul_le_mul_of_nonneg_right
      (show (1 + freqSq L k) * freqSq L k ≤ (1 + freqSq L k) ^ 2 by nlinarith [freqSq_nonneg L k])
      hnn]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  have hcomp (i : Fin 2) : ‖vecConvect2D L hL u v i‖ ^ 2 ≤
      ladyzhenskayaConst L ^ 2 * ‖u‖ ^ 2 * ‖v i‖ ^ 2 := by
    let d0 := partialDeriv2D L 0 1 (inclusion (by norm_num : (1 : ℝ) + 1 ≤ 2) (v i))
    let d1 := partialDeriv2D L 1 1 (inclusion (by norm_num : (1 : ℝ) + 1 ≤ 2) (v i))
    have htri : ‖vecConvect2D L hL u v i‖ ≤
      ladyzhenskayaConst L * (‖u 0‖ * ‖d0‖ + ‖u 1‖ * ‖d1‖) := by
      rw [vecConvect2D_apply, Fin.sum_univ_two]
      exact (norm_add_le _ _).trans (by
        linarith [norm_mulH1ToL2_le L hL (u 0) d0, norm_mulH1ToL2_le L hL (u 1) d1])
    have hcs : (‖u 0‖ * ‖d0‖ + ‖u 1‖ * ‖d1‖) ^ 2 ≤ ‖u‖ ^ 2 * ‖v i‖ ^ 2 := by
      have h1 : (‖u 0‖ * ‖d0‖ + ‖u 1‖ * ‖d1‖) ^ 2 ≤
        (‖u 0‖ ^ 2 + ‖u 1‖ ^ 2) * (‖d0‖ ^ 2 + ‖d1‖ ^ 2) := by
        nlinarith [sq_nonneg (‖u 0‖ * ‖d1‖ - ‖u 1‖ * ‖d0‖)]
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      exact h1.trans (mul_le_mul_of_nonneg_left (hdv (v i)) (by positivity))
    refine (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans ?_
    rw [mul_pow]; exact (mul_le_mul_of_nonneg_left hcs (sq_nonneg _)).trans_eq (by ring)
  have hv_sq : ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 = ‖v‖ ^ 2 := by rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  calc ‖vecConvect2D L hL u v 0‖ ^ 2 + ‖vecConvect2D L hL u v 1‖ ^ 2
    _ ≤ ladyzhenskayaConst L ^ 2 * ‖u‖ ^ 2 * ‖v 0‖ ^ 2 +
          ladyzhenskayaConst L ^ 2 * ‖u‖ ^ 2 * ‖v 1‖ ^ 2 := add_le_add (hcomp 0) (hcomp 1)
    _ = (ladyzhenskayaConst L * ‖u‖ * ‖v‖) ^ 2 := by rw [mul_pow, mul_pow, ← hv_sq]; ring

/-- Joint continuity of `(u, v) ↦ vecConvect2D L hL u v`. -/
theorem continuous_vecConvect2D :
    Continuous (fun p : PeriodicVecField2D L 1 × PeriodicVecField2D L 2 ↦
      vecConvect2D L hL p.1 p.2) := by
  have hbm : IsBoundedBilinearMap ℂ (fun p : PeriodicVecField2D L 1 × PeriodicVecField2D L 2 ↦
      vecConvect2D L hL p.1 p.2) :=
    { add_left := vecConvect2D_add_left L hL, smul_left := vecConvect2D_smul_left L hL
      add_right := vecConvect2D_add_right L hL, smul_right := vecConvect2D_smul_right L hL
      bound := ⟨ladyzhenskayaConst L, ladyzhenskayaConst_pos L, norm_vecConvect2D_le L hL⟩ }
  exact hbm.continuous

/-- Weak 2D convective trilinear form `b(u, v, w) = -∑_{i,j} Re ⟪u_j v_i, ∂_j w_i⟫_{L²}`. -/
def weakConvectForm2D (u v w : PeriodicVecField2D L 1) : ℝ :=
  -(∑ i : Fin 2, ∑ j : Fin 2,
    (⟪mulH1ToL2 L hL (u j) (v i),
      partialDeriv2D L j 0 (inclusion (by norm_num : (0 : ℝ) + 1 ≤ 1) (w i))⟫_ℂ).re)

theorem weakConvectForm2D_def (u v w : PeriodicVecField2D L 1) :
    weakConvectForm2D L hL u v w = -(∑ i : Fin 2, ∑ j : Fin 2,
      (⟪mulH1ToL2 L hL (u j) (v i),
        partialDeriv2D L j 0 (inclusion (by norm_num : (0 : ℝ) + 1 ≤ 1) (w i))⟫_ℂ).re) := by rfl

@[simp] theorem weakConvectForm2D_zero_left (v w : PeriodicVecField2D L 1) :
    weakConvectForm2D L hL 0 v w = 0 := by simp [weakConvectForm2D_def]

@[simp] theorem weakConvectForm2D_zero_mid (u w : PeriodicVecField2D L 1) :
    weakConvectForm2D L hL u 0 w = 0 := by simp [weakConvectForm2D_def]

@[simp] theorem weakConvectForm2D_zero_right (u v : PeriodicVecField2D L 1) :
    weakConvectForm2D L hL u v 0 = 0 := by simp [weakConvectForm2D_def]

theorem weakConvectForm2D_add_left (u₁ u₂ v w : PeriodicVecField2D L 1) :
    weakConvectForm2D L hL (u₁ + u₂) v w =
      weakConvectForm2D L hL u₁ v w + weakConvectForm2D L hL u₂ v w := by
  simp only [weakConvectForm2D_def, PiLp.add_apply, map_add, add_apply, inner_add_left,
    Complex.add_re, Finset.sum_add_distrib, neg_add]

theorem weakConvectForm2D_add_mid (u v₁ v₂ w : PeriodicVecField2D L 1) :
    weakConvectForm2D L hL u (v₁ + v₂) w =
      weakConvectForm2D L hL u v₁ w + weakConvectForm2D L hL u v₂ w := by
  simp only [weakConvectForm2D_def, PiLp.add_apply, map_add, inner_add_left, Complex.add_re,
    Finset.sum_add_distrib, neg_add]

theorem weakConvectForm2D_add_right (u v w₁ w₂ : PeriodicVecField2D L 1) :
    weakConvectForm2D L hL u v (w₁ + w₂) =
      weakConvectForm2D L hL u v w₁ + weakConvectForm2D L hL u v w₂ := by
  simp only [weakConvectForm2D_def, PiLp.add_apply, map_add, inner_add_right, Complex.add_re,
    Finset.sum_add_distrib, neg_add]

theorem weakConvectForm2D_smul_real_left (c : ℝ) (u v w : PeriodicVecField2D L 1) :
    weakConvectForm2D L hL (c • u) v w = c * weakConvectForm2D L hL u v w := by
  rw [show c • u = (c : ℂ) • u from rfl, weakConvectForm2D_def, weakConvectForm2D_def]
  simp only [PiLp.smul_apply, map_smul, smul_apply, inner_smul_left, Complex.conj_ofReal,
    Complex.re_ofReal_mul, ← Finset.mul_sum, mul_neg]

theorem weakConvectForm2D_smul_real_mid (c : ℝ) (u v w : PeriodicVecField2D L 1) :
    weakConvectForm2D L hL u (c • v) w = c * weakConvectForm2D L hL u v w := by
  rw [show c • v = (c : ℂ) • v from rfl, weakConvectForm2D_def, weakConvectForm2D_def]
  simp only [PiLp.smul_apply, map_smul, inner_smul_left, Complex.conj_ofReal,
    Complex.re_ofReal_mul, ← Finset.mul_sum, mul_neg]

theorem weakConvectForm2D_smul_real_right (c : ℝ) (u v w : PeriodicVecField2D L 1) :
    weakConvectForm2D L hL u v (c • w) = c * weakConvectForm2D L hL u v w := by
  rw [show c • w = (c : ℂ) • w from rfl, weakConvectForm2D_def, weakConvectForm2D_def]
  simp only [PiLp.smul_apply, map_smul, inner_smul_right, Complex.re_ofReal_mul,
    ← Finset.mul_sum, mul_neg]

theorem weakConvectForm2D_sub_left (u₁ u₂ v w : PeriodicVecField2D L 1) :
    weakConvectForm2D L hL (u₁ - u₂) v w =
      weakConvectForm2D L hL u₁ v w - weakConvectForm2D L hL u₂ v w := by
  rw [sub_eq_add_neg, show -u₂ = (-1 : ℝ) • u₂ by simp, weakConvectForm2D_add_left,
    weakConvectForm2D_smul_real_left]; ring

theorem weakConvectForm2D_sub_mid (u v₁ v₂ w : PeriodicVecField2D L 1) :
    weakConvectForm2D L hL u (v₁ - v₂) w =
      weakConvectForm2D L hL u v₁ w - weakConvectForm2D L hL u v₂ w := by
  rw [sub_eq_add_neg, show -v₂ = (-1 : ℝ) • v₂ by simp, weakConvectForm2D_add_mid,
    weakConvectForm2D_smul_real_mid]; ring

theorem weakConvectForm2D_sub_right (u v w₁ w₂ : PeriodicVecField2D L 1) :
    weakConvectForm2D L hL u v (w₁ - w₂) =
      weakConvectForm2D L hL u v w₁ - weakConvectForm2D L hL u v w₂ := by
  rw [sub_eq_add_neg, show -w₂ = (-1 : ℝ) • w₂ by simp, weakConvectForm2D_add_right,
    weakConvectForm2D_smul_real_right]; ring

/-- **Sharp Ladyzhenskaya bound for `weakConvectForm2D` (gradient form)**. -/
theorem abs_weakConvectForm2D_le_grad (u v w : PeriodicVecField2D L 1) :
    |weakConvectForm2D L hL u v w| ≤ ladyzhenskayaConst L *
      Real.sqrt (‖inclusionVec2D (by norm_num : (0 : ℝ) ≤ 1) u‖ * ‖u‖) *
      Real.sqrt (‖inclusionVec2D (by norm_num : (0 : ℝ) ≤ 1) v‖ * ‖v‖) *
      Real.sqrt (vecGradNormSq2D w) := by
  have h1 : |weakConvectForm2D L hL u v w| ≤ ∑ i : Fin 2, ∑ j : Fin 2,
      ‖mulH1ToL2 L hL (u j) (v i)‖ *
        ‖partialDeriv2D L j 0 (inclusion (by norm_num : (0 : ℝ) + 1 ≤ 1) (w i))‖ := by
    rw [weakConvectForm2D_def, abs_neg]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦
        (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)))
  have hcs : (∑ i : Fin 2, ∑ j : Fin 2, ‖mulH1ToL2 L hL (u j) (v i)‖ *
        ‖partialDeriv2D L j 0 (inclusion (by norm_num : (0 : ℝ) + 1 ≤ 1) (w i))‖) ^ 2 ≤
      (∑ i : Fin 2, ∑ j : Fin 2, ‖mulH1ToL2 L hL (u j) (v i)‖ ^ 2) * vecGradNormSq2D w := by
    rw [vecGradNormSq2D_def]
    simpa only [Fintype.sum_prod_type] using Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ : Finset (Fin 2 × Fin 2)) (fun p ↦ ‖mulH1ToL2 L hL (u p.2) (v p.1)‖)
      (fun p ↦ ‖partialDeriv2D L p.2 0 (inclusion (by norm_num : (0 : ℝ) + 1 ≤ 1) (w p.1))‖)
  have hC := ladyzhenskayaConst_nonneg L
  refine (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) two_ne_zero).1 ?_
  refine (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans (hcs.trans ?_)
  exact (mul_le_mul_of_nonneg_right (sum_mulH1ToL2_norm_sq_le L hL u v)
    (vecGradNormSq2D_nonneg w)).trans_eq (by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      Real.sq_sqrt (vecGradNormSq2D_nonneg w)])

/-- **Sharp Ladyzhenskaya bound for `weakConvectForm2D`**. -/
theorem abs_weakConvectForm2D_le (u v w : PeriodicVecField2D L 1) :
    |weakConvectForm2D L hL u v w| ≤ ladyzhenskayaConst L *
      Real.sqrt (‖inclusionVec2D (by norm_num : (0 : ℝ) ≤ 1) u‖ * ‖u‖) *
      Real.sqrt (‖inclusionVec2D (by norm_num : (0 : ℝ) ≤ 1) v‖ * ‖v‖) * ‖w‖ := by
  have hle : vecGradNormSq2D w ≤ ‖w‖ ^ 2 := by
    linarith [norm_sq_h1_eq_l2_add_grad w,
      sq_nonneg ‖inclusionVec2D (by norm_num : (0 : ℝ) ≤ 1) w‖]
  have hgw : Real.sqrt (vecGradNormSq2D w) ≤ ‖w‖ :=
    (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (norm_nonneg w))
  have := ladyzhenskayaConst_nonneg L
  exact (abs_weakConvectForm2D_le_grad L hL u v w).trans
    (mul_le_mul_of_nonneg_left hgw (by positivity))

private lemma finite_convect_inner_re_zero (N : ℕ) {u : PeriodicVecField2D L 1}
    (hu_real : IsRealVec2D u) (hu_div : IsDivFreeCoeff2D u) (f : PeriodicBoxSobolev L 2)
    (hf_supp : ∀ k, k ∉ modeBox 2 N → f.coeff k = 0)
    (hu_supp : ∀ i k, k ∉ modeBox 2 N → (u i).coeff k = 0) :
    (⟪∑ j : Fin 2, mulH1ToL2 L hL (u j)
        (partialDeriv2D L j 1 (inclusion (by norm_num : (1 : ℝ) + 1 ≤ 2) f)),
      inclusion (by norm_num : (0 : ℝ) ≤ 2) f⟫_ℂ).re = 0 := by
  let S := modeBox 2 N
  let T : Finset (((Fin 2 → ℤ) × (Fin 2 → ℤ)) × (Fin 2 → ℤ)) :=
    ((S ×ˢ S) ×ˢ S).filter fun p ↦ p.1.1 + p.1.2 = p.2
  let term (p : ((Fin 2 → ℤ) × (Fin 2 → ℤ)) × (Fin 2 → ℤ)) : ℂ :=
    (∑ j : Fin 2, starRingEnd ℂ ((u j).coeff p.1.1) *
      (-Complex.I * (freq L p.1.2 j : ℂ))) * starRingEnd ℂ (f.coeff p.1.2) * f.coeff p.2
  have hconv_coeff (j : Fin 2) (k : Fin 2 → ℤ) :
      (mulH1ToL2 L hL (u j)
        (partialDeriv2D L j 1 (inclusion (by norm_num : (1 : ℝ) + 1 ≤ 2) f))).coeff k =
      ∑ m ∈ S, (u j).coeff m * (Complex.I * (freq L (k - m) j : ℂ) * f.coeff (k - m)) := by
    simp only [mulH1ToL2_coeff, partialDeriv2D_coeff, inclusion_coeff]
    exact tsum_eq_sum fun m hm ↦ by simp [hu_supp j m hm]
  have hinner_eq :
      ⟪∑ j : Fin 2, mulH1ToL2 L hL (u j)
          (partialDeriv2D L j 1 (inclusion (by norm_num : (1 : ℝ) + 1 ≤ 2) f)),
        inclusion (by norm_num : (0 : ℝ) ≤ 2) f⟫_ℂ = (boxVol L : ℂ) * ∑ p ∈ T, term p := by
    have hsum_T : ∑ p ∈ T, term p = ∑ k ∈ S, ∑ m ∈ S, ∑ j : Fin 2,
        starRingEnd ℂ ((u j).coeff m) *
          (-Complex.I * (freq L (k - m) j : ℂ) * starRingEnd ℂ (f.coeff (k - m))) * f.coeff k := by
      simp only [T, Finset.sum_filter]; rw [Finset.sum_product, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hkm : k - m ∈ S
      · rw [Finset.sum_eq_single (k - m)]
        · simp only [add_sub_cancel, ↓reduceIte, term, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        · intro n _ hne; exact ite_eq_right_iff.mpr fun h ↦ absurd (eq_sub_of_add_eq' h) hne
        · exact fun h ↦ absurd hkm h
      · rw [Finset.sum_eq_zero fun n hn ↦ ite_eq_right_iff.mpr fun h ↦
          absurd (by dsimp only at h; rw [← h, add_sub_cancel_left]; exact hn) hkm]
        simp [hf_supp (k - m) hkm]
    have h1 (j : Fin 2) :
        ⟪mulH1ToL2 L hL (u j)
            (partialDeriv2D L j 1 (inclusion (by norm_num : (1 : ℝ) + 1 ≤ 2) f)),
          inclusion (by norm_num : (0 : ℝ) ≤ 2) f⟫_ℂ =
        (boxVol L : ℂ) * ∑ k ∈ S, ∑ m ∈ S, starRingEnd ℂ ((u j).coeff m) *
          (-Complex.I * (freq L (k - m) j : ℂ) * starRingEnd ℂ (f.coeff (k - m))) * f.coeff k := by
      rw [← (hasSum_inner _ _).tsum_eq,
        tsum_eq_sum (s := S) (fun k hk ↦ by simp [inclusion_coeff, hf_supp k hk]), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Real.rpow_zero, mul_one, inclusion_coeff, hconv_coeff, map_sum, map_mul,
        Complex.conj_I, Complex.conj_ofReal, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum_T, sum_inner]; simp_rw [h1, ← Finset.mul_sum]; congr 1
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have hZ_conj : starRingEnd ℂ (∑ p ∈ T, term p) = -(∑ p ∈ T, term p) := by
    rw [map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun p _ ↦ ((-p.1.1, p.2), p.1.2)) ?_ ?_ ?_ ?_
    · intro p hp; simp only [T, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨⟨neg_mem_modeBox hp.1.1.1, hp.1.2⟩, hp.1.1.2⟩, by rw [← hp.2]; abel⟩
    · intro _ _ _ _ h
      have h1 := congrArg (fun q : ((Fin 2 → ℤ) × (Fin 2 → ℤ)) × (Fin 2 → ℤ) ↦ -q.1.1) h
      have h2 := congrArg (fun q : ((Fin 2 → ℤ) × (Fin 2 → ℤ)) × (Fin 2 → ℤ) ↦ q.2) h
      have h3 := congrArg (fun q : ((Fin 2 → ℤ) × (Fin 2 → ℤ)) × (Fin 2 → ℤ) ↦ q.1.2) h
      simp only [neg_neg] at h1; exact Prod.ext (Prod.ext h1 h2) h3
    · intro q hq; refine ⟨((-q.1.1, q.2), q.1.2), ?_, by simp⟩
      simp only [T, Finset.mem_filter, Finset.mem_product] at hq ⊢
      exact ⟨⟨⟨neg_mem_modeBox hq.1.1.1, hq.1.2⟩, hq.1.1.2⟩, by rw [← hq.2]; abel⟩
    · intro p hp
      simp only [term, Fin.sum_univ_two, map_mul, map_add, map_neg, Complex.conj_I,
        Complex.conj_ofReal, neg_neg, starRingEnd_self_apply,
        (isRealVec2D_iff _).1 hu_real 0 p.1.1, (isRealVec2D_iff _).1 hu_real 1 p.1.1,
        ← (Finset.mem_filter.1 hp).2, freq_add, Complex.ofReal_add]
      linear_combination -(Complex.I * f.coeff p.1.2 * starRingEnd ℂ (f.coeff (p.1.1 + p.1.2))) *
        (isDivFreeCoeff2D_iff _).1 hu_div p.1.1
  rw [hinner_eq, Complex.re_ofReal_mul]
  have hre : (∑ p ∈ T, term p).re = 0 := by
    have := congrArg Complex.re hZ_conj; simp only [Complex.conj_re, Complex.neg_re] at this
    linarith
  rw [hre, MulZeroClass.mul_zero]

/-- Consistency of `weakConvectForm2D` with `vecConvect2D`. -/
theorem weakConvectForm2D_eq_re_inner_vecConvect2D {u : PeriodicVecField2D L 1}
    (hu_div : IsDivFreeCoeff2D u) (v : PeriodicVecField2D L 2) (w : PeriodicVecField2D L 1) :
    weakConvectForm2D L hL u (inclusionVec2D (by norm_num : (1 : ℝ) ≤ 2) v) w =
      (⟪vecConvect2D L hL u v, inclusionVec2D (by norm_num : (0 : ℝ) ≤ 1) w⟫_ℂ).re := by
  have heq (N : ℕ) :
      weakConvectForm2D L hL (galerkinProj2D L 1 N u)
        (inclusionVec2D (by norm_num : (1 : ℝ) ≤ 2) v) w =
      (⟪vecConvect2D L hL (galerkinProj2D L 1 N u) v,
        inclusionVec2D (by norm_num : (0 : ℝ) ≤ 1) w⟫_ℂ).re := by
    let uN := galerkinProj2D L 1 N u
    have hdivN := isDivFreeCoeff_galerkinProj2D L 1 N hu_div
    have hcoeff (i : Fin 2) (k : Fin 2 → ℤ) :
        ((vecConvect2D L hL uN v) i).coeff k = ∑ j : Fin 2, Complex.I * (freq L k j : ℂ) *
          (mulH1ToL2 L hL (uN j) (inclusion (by norm_num : (1 : ℝ) ≤ 2) (v i))).coeff k := by
      have ht (j : Fin 2) :
          (mulH1ToL2 L hL (uN j) (inclusion (by norm_num : (1 : ℝ) ≤ 2) (v i))).coeff k =
          ∑ m ∈ modeBox 2 N, (uN j).coeff m * (v i).coeff (k - m) := by
        simp only [mulH1ToL2_coeff, inclusion_coeff]
        exact tsum_eq_sum fun m hm ↦ by simp [uN, hm]
      simp only [vecConvect2D_coeff, ht, Finset.mul_sum]
      have hts (j : Fin 2) :
          ∑' m : Fin 2 → ℤ, (uN j).coeff m * (Complex.I * (freq L (k - m) j : ℂ) *
            (v i).coeff (k - m)) =
          ∑ m ∈ modeBox 2 N, (uN j).coeff m * (Complex.I * (freq L (k - m) j : ℂ) *
            (v i).coeff (k - m)) := tsum_eq_sum fun m hm ↦ by simp [uN, hm]
      simp_rw [hts]; rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ)]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hf (j : Fin 2) : freq L (k - m) j = freq L k j - freq L m j := by
        have := freq_add L (k - m) m j; rw [sub_add_cancel] at this; linarith
      simp only [Fin.sum_univ_two, hf, Complex.ofReal_sub]
      linear_combination -(Complex.I * (v i).coeff (k - m)) * (isDivFreeCoeff2D_iff _).1 hdivN m
    have hinner (i : Fin 2) :
        ⟪vecConvect2D L hL uN v i, inclusion (by norm_num : (0 : ℝ) ≤ 1) (w i)⟫_ℂ =
        -(∑ j : Fin 2, ⟪mulH1ToL2 L hL (uN j) (inclusion (by norm_num : (1 : ℝ) ≤ 2) (v i)),
          partialDeriv2D L j 0 (inclusion (by norm_num : (0 : ℝ) + 1 ≤ 1) (w i))⟫_ℂ) := by
      have hs := ((hasSum_inner (mulH1ToL2 L hL (uN 0) (inclusion (by norm_num : (1 : ℝ) ≤
        2) (v i)))
        (partialDeriv2D L 0 0 (inclusion (by norm_num : (0 : ℝ) + 1 ≤ 1) (w i)))).add
        (hasSum_inner (mulH1ToL2 L hL (uN 1) (inclusion (by norm_num : (1 : ℝ) ≤ 2) (v i)))
        (partialDeriv2D L 1 0 (inclusion (by norm_num : (0 : ℝ) + 1 ≤ 1) (w i))))).neg
      rw [Fin.sum_univ_two]; refine (hasSum_inner _ _).unique (hs.congr_fun fun k ↦ ?_)
      simp only [Real.rpow_zero, mul_one, hcoeff, inclusion_coeff, partialDeriv2D_coeff,
        Fin.sum_univ_two, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
    rw [PiLp.inner_apply, Fin.sum_univ_two, inclusionVec2D_apply, inclusionVec2D_apply,
      hinner 0, hinner 1, Complex.add_re, Complex.neg_re, Complex.neg_re, weakConvectForm2D_def,
      Fin.sum_univ_two]
    simp only [inclusionVec2D_apply, Complex.re_sum]; ring
  have ht_proj := tendsto_galerkinProj2D L 1 u
  have ht_ij (i j : Fin 2) : Tendsto (fun N ↦ (⟪mulH1ToL2 L hL (galerkinProj2D L 1 N u j)
      (inclusion (by norm_num : (1 : ℝ) ≤ 2) (v i)),
      partialDeriv2D L j 0 (inclusion (by norm_num : (0 : ℝ) + 1 ≤ 1) (w i))⟫_ℂ).re) atTop
      (𝓝 (⟪mulH1ToL2 L hL (u j) (inclusion (by norm_num : (1 : ℝ) ≤ 2) (v i)),
        partialDeriv2D L j 0 (inclusion (by norm_num : (0 : ℝ) + 1 ≤ 1) (w i))⟫_ℂ).re) := by
    have hj := (PiLp.continuous_apply 2 _ j).continuousAt.tendsto.comp ht_proj
    have hm : Tendsto (fun N ↦ mulH1ToL2 L hL (galerkinProj2D L 1 N u j)
        (inclusion (by norm_num : (1 : ℝ) ≤ 2) (v i))) atTop
        (𝓝 (mulH1ToL2 L hL (u j) (inclusion (by norm_num : (1 : ℝ) ≤ 2) (v i)))) :=
      ((mulH1ToL2 L hL).isBoundedBilinearMap.continuous.comp
        (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp hj
    exact Complex.continuous_re.continuousAt.tendsto.comp
      ((Continuous.inner continuous_id continuous_const).continuousAt.tendsto.comp hm)
  have ht_lhs : Tendsto (fun N ↦ weakConvectForm2D L hL (galerkinProj2D L 1 N u)
      (inclusionVec2D (by norm_num : (1 : ℝ) ≤ 2) v) w) atTop
      (𝓝 (weakConvectForm2D L hL u (inclusionVec2D (by norm_num : (1 : ℝ) ≤ 2) v) w)) := by
    simp only [weakConvectForm2D_def, Fin.sum_univ_two, inclusionVec2D_apply]
    exact (((ht_ij 0 0).add (ht_ij 0 1)).add ((ht_ij 1 0).add (ht_ij 1 1))).neg
  have ht_rhs : Tendsto (fun N ↦ (⟪vecConvect2D L hL (galerkinProj2D L 1 N u) v,
      inclusionVec2D (by norm_num : (0 : ℝ) ≤ 1) w⟫_ℂ).re) atTop
      (𝓝 (⟪vecConvect2D L hL u v, inclusionVec2D (by norm_num : (0 : ℝ) ≤ 1) w⟫_ℂ).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp <|
      (Continuous.inner continuous_id continuous_const).continuousAt.tendsto.comp <|
        ((continuous_vecConvect2D L hL).comp
          (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp ht_proj
  exact tendsto_nhds_unique ht_lhs (ht_rhs.congr fun N ↦ (heq N).symm)

/-- Skew-symmetry of `vecConvect2D`: `Re ⟪(u · ∇) v, v⟫_{L²} = 0` for real div-free `u`. -/
theorem re_inner_vecConvect2D_self {u : PeriodicVecField2D L 1} (hu_real : IsRealVec2D u)
    (hu_div : IsDivFreeCoeff2D u) (v : PeriodicVecField2D L 2) :
    (⟪vecConvect2D L hL u v, inclusionVec2D (by norm_num : (0 : ℝ) ≤ 2) v⟫_ℂ).re = 0 := by
  have hN (N : ℕ) : (⟪vecConvect2D L hL (galerkinProj2D L 1 N u) (galerkinProj2D L 2 N v),
      inclusionVec2D (by norm_num : (0 : ℝ) ≤ 2) (galerkinProj2D L 2 N v)⟫_ℂ).re = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two, Complex.add_re]
    have hi (i : Fin 2) : (⟪vecConvect2D L hL (galerkinProj2D L 1 N u) (galerkinProj2D L 2 N v) i,
        inclusion (by norm_num : (0 : ℝ) ≤ 2) (galerkinProj2D L 2 N v i)⟫_ℂ).re = 0 :=
      finite_convect_inner_re_zero L hL N (isRealVec_galerkinProj2D L 1 N hu_real)
        (isDivFreeCoeff_galerkinProj2D L 1 N hu_div) (galerkinProj2D L 2 N v i)
        (fun _ hk ↦ by simp [hk]) (fun _ _ hk ↦ by simp [hk])
    rw [inclusionVec2D_apply, inclusionVec2D_apply, hi 0, hi 1, add_zero]
  have ht_conv := (continuous_vecConvect2D L hL).continuousAt.tendsto.comp
    ((tendsto_galerkinProj2D L 1 u).prodMk_nhds (tendsto_galerkinProj2D L 2 v))
  have ht_v := (inclusionVec2D (by norm_num : (0 : ℝ) ≤ 2)).continuous.continuousAt.tendsto.comp
    (tendsto_galerkinProj2D L 2 v)
  exact tendsto_nhds_unique (Complex.continuous_re.continuousAt.tendsto.comp (ht_conv.inner ht_v))
    (tendsto_const_nhds.congr fun N ↦ (hN N).symm)

/-- Vanishing of the weak trilinear form on the diagonal: `b(u, v, v) = 0`. -/
theorem weakConvectForm2D_self {u : PeriodicVecField2D L 1} (hu_real : IsRealVec2D u)
    (hu_div : IsDivFreeCoeff2D u) (v : PeriodicVecField2D L 1) :
    weakConvectForm2D L hL u v v = 0 := by
  have hN (N : ℕ) :
      weakConvectForm2D L hL u (galerkinProj2D L 1 N v) (galerkinProj2D L 1 N v) = 0 := by
    let vN := galerkinLift2D L 1 2 N v
    have hproj : inclusionVec2D (by norm_num : (1 : ℝ) ≤ 2) vN = galerkinProj2D L 1 N v := by
      rw [inclusionVec_galerkinLift2D, galerkinLift2D_same]
    rw [← hproj, weakConvectForm2D_eq_re_inner_vecConvect2D L hL hu_div vN _, inclusionVec2D_comp]
    exact re_inner_vecConvect2D_self L hL hu_real hu_div vN
  have ht_ij (i j : Fin 2) : Tendsto (fun N ↦ (⟪mulH1ToL2 L hL (u j) (galerkinProj2D L 1 N v i),
      partialDeriv2D L j 0 (inclusion (by norm_num : (0 : ℝ) + 1 ≤ 1)
        (galerkinProj2D L 1 N v i))⟫_ℂ).re) atTop
      (𝓝 (⟪mulH1ToL2 L hL (u j) (v i),
        partialDeriv2D L j 0 (inclusion (by norm_num : (0 : ℝ) + 1 ≤ 1) (v i))⟫_ℂ).re) := by
    have hi :=
      (PiLp.continuous_apply 2 _ i).continuousAt.tendsto.comp (tendsto_galerkinProj2D L 1 v)
    have h1 := (mulH1ToL2 L hL (u j)).continuous.continuousAt.tendsto.comp hi
    have h2 := ((partialDeriv2D L j 0).continuous.comp
      (inclusion (by norm_num : (0 : ℝ) + 1 ≤ 1)).continuous).continuousAt.tendsto.comp hi
    exact Complex.continuous_re.continuousAt.tendsto.comp (h1.inner h2)
  have ht : Tendsto (fun N ↦ weakConvectForm2D L hL u (galerkinProj2D L 1 N v)
      (galerkinProj2D L 1 N v)) atTop (𝓝 (weakConvectForm2D L hL u v v)) := by
    simp only [weakConvectForm2D_def, Fin.sum_univ_two]
    exact (((ht_ij 0 0).add (ht_ij 0 1)).add ((ht_ij 1 0).add (ht_ij 1 1))).neg
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr fun N ↦ (hN N).symm)

/-- Antisymmetry of the weak trilinear form: `b(u, v, w) + b(u, w, v) = 0`. -/
theorem weakConvectForm2D_skew {u : PeriodicVecField2D L 1} (hu_real : IsRealVec2D u)
    (hu_div : IsDivFreeCoeff2D u) (v w : PeriodicVecField2D L 1) :
    weakConvectForm2D L hL u v w + weakConvectForm2D L hL u w v = 0 := by
  have h := weakConvectForm2D_self L hL hu_real hu_div (v + w)
  rw [weakConvectForm2D_add_mid, weakConvectForm2D_add_right, weakConvectForm2D_add_right,
    weakConvectForm2D_self L hL hu_real hu_div v,
    weakConvectForm2D_self L hL hu_real hu_div w] at h
  linarith

private lemma curl_vecConvect2D_coeff_finite (N : ℕ) {v : PeriodicVecField2D L 3}
    (hv_div : IsDivFreeCoeff2D v) (hv_supp : ∀ i k, k ∉ modeBox 2 N → (v i).coeff k = 0)
    (k : Fin 2 → ℤ) :
    let ω : PeriodicBoxSobolev L 2 :=
      partialDeriv2D L 0 2 (inclusion (by norm_num : (2 : ℝ) + 1 ≤ 3) (v 1)) -
        partialDeriv2D L 1 2 (inclusion (by norm_num : (2 : ℝ) + 1 ≤ 3) (v 0))
    let C : PeriodicVecField2D L 0 :=
      vecConvect2D L hL (inclusionVec2D (by norm_num : (1 : ℝ) ≤ 3) v)
        (inclusionVec2D (by norm_num : (2 : ℝ) ≤ 3) v)
    Complex.I * (freq L k 0 : ℂ) * (C 1).coeff k - Complex.I * (freq L k 1 : ℂ) * (C 0).coeff k =
      (∑ j : Fin 2, mulH1ToL2 L hL (inclusion (by norm_num : (1 : ℝ) ≤ 3) (v j))
        (partialDeriv2D L j 1 (inclusion (by norm_num : (1 : ℝ) + 1 ≤ 2) ω))).coeff k := by
  intro ω C
  let S := modeBox 2 N
  have hCi (i : Fin 2) : (C i).coeff k = ∑ m ∈ S,
      ((v 0).coeff m * (Complex.I * (freq L (k - m) 0 : ℂ)) +
        (v 1).coeff m * (Complex.I * (freq L (k - m) 1 : ℂ))) * (v i).coeff (k - m) := by
    simp only [C, vecConvect2D_coeff, inclusionVec2D_apply, inclusion_coeff, Fin.sum_univ_two]
    rw [tsum_eq_sum (s := S) (fun m hm ↦ by simp [hv_supp 0 m hm]),
      tsum_eq_sum (s := S) (fun m hm ↦ by simp [hv_supp 1 m hm]), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hrhs : (∑ j : Fin 2, mulH1ToL2 L hL (inclusion (by norm_num : (1 : ℝ) ≤ 3) (v j))
      (partialDeriv2D L j 1 (inclusion (by norm_num : (1 : ℝ) + 1 ≤ 2) ω))).coeff k =
    ∑ m ∈ S, ((v 0).coeff m * (Complex.I * (freq L (k - m) 0 : ℂ)) +
      (v 1).coeff m * (Complex.I * (freq L (k - m) 1 : ℂ))) *
      (Complex.I * (freq L (k - m) 0 : ℂ) * (v 1).coeff (k - m) -
        Complex.I * (freq L (k - m) 1 : ℂ) * (v 0).coeff (k - m)) := by
    simp only [Fin.sum_univ_two, add_coeff, mulH1ToL2_coeff, inclusion_coeff, partialDeriv2D_coeff,
      ω, sub_coeff]
    rw [tsum_eq_sum (s := S) (fun m hm ↦ by simp [hv_supp 0 m hm]),
      tsum_eq_sum (s := S) (fun m hm ↦ by simp [hv_supp 1 m hm]), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  let F (m : Fin 2 → ℤ) : ℂ :=
    ((v 0).coeff m * (freq L (k - m) 0 : ℂ) + (v 1).coeff m * (freq L (k - m) 1 : ℂ)) *
      ((freq L m 0 : ℂ) * (v 1).coeff (k - m) - (freq L m 1 : ℂ) * (v 0).coeff (k - m))
  have hF_sum : ∑ m ∈ S, F m = 0 := by
    let Sf := S.filter fun m ↦ k - m ∈ S
    have hsf : ∑ m ∈ S, F m = ∑ m ∈ Sf, F m := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hkm : k - m ∈ S
      · simp [hkm]
      · simp [hkm, F, hv_supp 0 (k - m) hkm, hv_supp 1 (k - m) hkm]
    have hsym : ∑ m ∈ Sf, F m = ∑ m ∈ Sf, F (k - m) := by
      refine Finset.sum_bij (fun m _ ↦ k - m) ?_ ?_ ?_ (fun m _ ↦ by rw [sub_sub_cancel])
      · intro m hm; simp only [Sf, Finset.mem_filter] at hm ⊢
        exact ⟨hm.2, by simpa using hm.1⟩
      · intro _ _ _ _ h; exact sub_right_inj.1 h
      · intro m hm; refine ⟨k - m, ?_, sub_sub_cancel k m⟩
        simp only [Sf, Finset.mem_filter] at hm ⊢; exact ⟨hm.2, by simpa using hm.1⟩
    have hadd : (∑ m ∈ Sf, F m) + (∑ m ∈ Sf, F (k - m)) = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      simp only [F, sub_sub_cancel]
      linear_combination ((freq L (k - m) 0 : ℂ) * (v 1).coeff (k - m) -
          (freq L (k - m) 1 : ℂ) * (v 0).coeff (k - m)) *
          (isDivFreeCoeff2D_iff _).1 hv_div m +
        ((freq L m 0 : ℂ) * (v 1).coeff m - (freq L m 1 : ℂ) * (v 0).coeff m) *
          (isDivFreeCoeff2D_iff _).1 hv_div (k - m)
    have h2 : (2 : ℂ) * ∑ m ∈ Sf, F m = 0 := by linear_combination hadd + hsym
    rw [hsf]; exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
  rw [hCi 1, hCi 0, hrhs, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hdiff : (∑ m ∈ S, (Complex.I * (freq L k 0 : ℂ) *
        (((v 0).coeff m * (Complex.I * (freq L (k - m) 0 : ℂ)) +
          (v 1).coeff m * (Complex.I * (freq L (k - m) 1 : ℂ))) * (v 1).coeff (k - m)) -
      Complex.I * (freq L k 1 : ℂ) *
        (((v 0).coeff m * (Complex.I * (freq L (k - m) 0 : ℂ)) +
          (v 1).coeff m * (Complex.I * (freq L (k - m) 1 : ℂ))) * (v 0).coeff (k - m)))) -
    (∑ m ∈ S, ((v 0).coeff m * (Complex.I * (freq L (k - m) 0 : ℂ)) +
        (v 1).coeff m * (Complex.I * (freq L (k - m) 1 : ℂ))) *
      (Complex.I * (freq L (k - m) 0 : ℂ) * (v 1).coeff (k - m) -
        Complex.I * (freq L (k - m) 1 : ℂ) * (v 0).coeff (k - m))) =
    Complex.I ^ 2 * ∑ m ∈ S, F m := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hf0 : freq L k 0 = freq L m 0 + freq L (k - m) 0 := by rw [← freq_add, add_sub_cancel]
    have hf1 : freq L k 1 = freq L m 1 + freq L (k - m) 1 := by rw [← freq_add, add_sub_cancel]
    simp only [F, hf0, hf1, Complex.ofReal_add]; ring
  rw [hF_sum, MulZeroClass.mul_zero] at hdiff
  exact sub_eq_zero.1 hdiff

private lemma mode_enstrophy_inner_eq (ξ0 ξ1 : ℝ) (c0 c1 v0 v1 : ℂ)
    (hdiv : (ξ0 : ℂ) * v0 + (ξ1 : ℂ) * v1 = 0) :
    starRingEnd ℂ (Complex.I * (ξ0 : ℂ) * c1 - Complex.I * (ξ1 : ℂ) * c0) *
        (Complex.I * (ξ0 : ℂ) * v1 - Complex.I * (ξ1 : ℂ) * v0) =
      starRingEnd ℂ c0 * (((ξ0 ^ 2 + ξ1 ^ 2 : ℝ) : ℂ) * v0) +
        starRingEnd ℂ c1 * (((ξ0 ^ 2 + ξ1 ^ 2 : ℝ) : ℂ) * v1) := by
  simp only [map_sub, map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  linear_combination
    -((ξ0 : ℂ) * starRingEnd ℂ c0 + (ξ1 : ℂ) * starRingEnd ℂ c1) * hdiv -
    ((ξ0 : ℂ) * starRingEnd ℂ c1 - (ξ1 : ℂ) * starRingEnd ℂ c0) *
      ((ξ0 : ℂ) * v1 - (ξ1 : ℂ) * v0) * Complex.I_sq

private lemma re_inner_vecConvect2D_negLaplacian_finite (N : ℕ) {v : PeriodicVecField2D L 3}
    (hv_real : IsRealVec2D v) (hv_div : IsDivFreeCoeff2D v)
    (hv_supp : ∀ i k, k ∉ modeBox 2 N → (v i).coeff k = 0) :
    (⟪vecConvect2D L hL (inclusionVec2D (by norm_num : (1 : ℝ) ≤ 3) v)
        (inclusionVec2D (by norm_num : (2 : ℝ) ≤ 3) v),
      vecNegLaplacian2D L 0 (inclusionVec2D (by norm_num : (0 : ℝ) + 2 ≤ 3) v)⟫_ℂ).re = 0 := by
  let ω : PeriodicBoxSobolev L 2 :=
    partialDeriv2D L 0 2 (inclusion (by norm_num : (2 : ℝ) + 1 ≤ 3) (v 1)) -
      partialDeriv2D L 1 2 (inclusion (by norm_num : (2 : ℝ) + 1 ≤ 3) (v 0))
  let C : PeriodicVecField2D L 0 :=
    vecConvect2D L hL (inclusionVec2D (by norm_num : (1 : ℝ) ≤ 3) v)
      (inclusionVec2D (by norm_num : (2 : ℝ) ≤ 3) v)
  have hinner : ⟪C, vecNegLaplacian2D L 0 (inclusionVec2D (by norm_num : (0 : ℝ) + 2 ≤ 3) v)⟫_ℂ =
      ⟪∑ j : Fin 2, mulH1ToL2 L hL (inclusion (by norm_num : (1 : ℝ) ≤ 3) (v j))
          (partialDeriv2D L j 1 (inclusion (by norm_num : (1 : ℝ) + 1 ≤ 2) ω)),
        inclusion (by norm_num : (0 : ℝ) ≤ 2) ω⟫_ℂ := by
    refine (hasSum_vec2D_inner _ _).unique <| (hasSum_inner _ _).congr_fun fun k ↦ ?_
    have hcurl := curl_vecConvect2D_coeff_finite L hL N hv_div hv_supp k
    dsimp only at hcurl
    rw [← hcurl]
    simp only [Real.rpow_zero, mul_one, vecNegLaplacian2D_coeff, inclusionVec2D_apply,
      inclusion_coeff, ω, sub_coeff, partialDeriv2D_coeff]
    rw [_root_.mul_assoc]; congr 1
    rw [show freqSq L k = freq L k 0 ^ 2 + freq L k 1 ^ 2 by rw [freqSq_def, Fin.sum_univ_two]]
    exact (mode_enstrophy_inner_eq (freq L k 0) (freq L k 1) ((C 0).coeff k) ((C 1).coeff k)
      ((v 0).coeff k) ((v 1).coeff k) ((isDivFreeCoeff2D_iff _).1 hv_div k)).symm
  change (⟪C, vecNegLaplacian2D L 0 (inclusionVec2D (by norm_num : (0 : ℝ) + 2 ≤ 3) v)⟫_ℂ).re = 0
  rw [hinner]
  have h0 := finite_convect_inner_re_zero L hL N (hv_real.inclusionVec (by norm_num : (1 : ℝ) ≤ 3))
    (hv_div.inclusionVec (by norm_num : (1 : ℝ) ≤ 3)) ω
    (fun k hk ↦ by
      simp only [ω, sub_coeff, partialDeriv2D_coeff, inclusion_coeff, hv_supp 0 k hk,
        hv_supp 1 k hk]; ring)
    (fun i k hk ↦ by simp only [inclusionVec2D_apply, inclusion_coeff, hv_supp i k hk])
  simpa only [inclusionVec2D_apply] using h0

/-- **2D Enstrophy Orthogonality**: for every real divergence-free `u ∈ H²(Ω)²`,
`Re ⟪(u · ∇) u, -Δu⟫_{L²} = 0`. -/
theorem re_inner_vecConvect2D_negLaplacian_eq_zero {u : PeriodicVecField2D L 2}
    (hu_real : IsRealVec2D u) (hu_div : IsDivFreeCoeff2D u) :
    (⟪vecConvect2D L hL (inclusionVec2D (by norm_num : (1 : ℝ) ≤ 2) u) u,
      vecNegLaplacian2D L 0 (inclusionVec2D (by norm_num : (0 : ℝ) + 2 ≤ 2) u)⟫_ℂ).re = 0 := by
  have hN (N : ℕ) : (⟪vecConvect2D L hL
      (inclusionVec2D (by norm_num : (1 : ℝ) ≤
        2) (galerkinProj2D L 2 N u)) (galerkinProj2D L 2 N u),
      vecNegLaplacian2D L 0
        (inclusionVec2D (by norm_num : (0 : ℝ) + 2 ≤ 2) (galerkinProj2D L 2 N u))⟫_ℂ).re = 0 := by
    let vN := galerkinLift2D L 2 3 N u
    have h2 : inclusionVec2D (by norm_num : (2 : ℝ) ≤ 3) vN = galerkinProj2D L 2 N u := by
      rw [inclusionVec_galerkinLift2D, galerkinLift2D_same]
    rw [← h2, inclusionVec2D_comp, inclusionVec2D_comp]
    exact re_inner_vecConvect2D_negLaplacian_finite L hL N
      (isRealVec_galerkinLift2D L 2 3 N hu_real)
      (isDivFreeCoeff_galerkinLift2D L 2 3 N hu_div) (fun _ _ hk ↦ by simp [vN, hk])
  have ht_u := tendsto_galerkinProj2D L 2 u
  have ht_conv := ((continuous_vecConvect2D L hL).comp
    ((inclusionVec2D (by norm_num : (1 : ℝ) ≤ 2)).continuous.prodMk
      continuous_id)).continuousAt.tendsto.comp ht_u
  have ht_lap := ((vecNegLaplacian2D L 0).continuous.comp
    (inclusionVec2D (by norm_num : (0 : ℝ) + 2 ≤ 2)).continuous).continuousAt.tendsto.comp ht_u
  exact tendsto_nhds_unique
    (Complex.continuous_re.continuousAt.tendsto.comp (ht_conv.inner ht_lap))
    (tendsto_const_nhds.congr fun N ↦ (hN N).symm)

/-! ### 2. `H⁻¹`--`H¹` Duality Pairing and Weak Convective Dual Operator (`weakConvectDual2D`) -/

private lemma dualPair_term_le {L : Fin 2 → ℝ} (f : PeriodicVecField2D L (-1))
    (w : PeriodicVecField2D L 1) (k : Fin 2 → ℤ) :
    ‖(boxVol L : ℂ) * (starRingEnd ℂ ((f 0).coeff k) * (w 0).coeff k +
      starRingEnd ℂ ((f 1).coeff k) * (w 1).coeff k)‖ ≤
    (boxVol L * (1 + freqSq L k) ^ (-1 : ℝ) * (‖(f 0).coeff k‖ ^ 2 + ‖(f 1).coeff k‖ ^ 2) +
      boxVol L * (1 + freqSq L k) ^ (1 : ℝ) * (‖(w 0).coeff k‖ ^ 2 + ‖(w 1).coeff k‖ ^ 2)) / 2 := by
  have hp : 0 < 1 + freqSq L k := by linarith [freqSq_nonneg L k]
  have hrp : (1 + freqSq L k) ^ (-1 : ℝ) * (1 + freqSq L k) ^ (1 : ℝ) = 1 := by
    rw [← Real.rpow_add hp]; norm_num
  set s1 := Real.sqrt ((1 + freqSq L k) ^ (-1 : ℝ))
  set s2 := Real.sqrt ((1 + freqSq L k) ^ (1 : ℝ))
  have hs12 : s1 * s2 = 1 := by rw [← Real.sqrt_mul (Real.rpow_nonneg hp.le _), hrp, Real.sqrt_one]
  have hs1sq : s1 ^ 2 = (1 + freqSq L k) ^ (-1 : ℝ) := Real.sq_sqrt (Real.rpow_nonneg hp.le _)
  have hs2sq : s2 ^ 2 = (1 + freqSq L k) ^ (1 : ℝ) := Real.sq_sqrt (Real.rpow_nonneg hp.le _)
  have htri : ‖(boxVol L : ℂ) * (starRingEnd ℂ ((f 0).coeff k) * (w 0).coeff k +
      starRingEnd ℂ ((f 1).coeff k) * (w 1).coeff k)‖ ≤
      boxVol L * (‖(f 0).coeff k‖ * ‖(w 0).coeff k‖ + ‖(f 1).coeff k‖ * ‖(w 1).coeff k‖) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (boxVol_pos L).le]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (boxVol_pos L).le
    simp only [norm_mul, Complex.norm_conj, le_refl]
  refine htri.trans ?_
  have hy (x y : ℝ) : x * y ≤ ((1 + freqSq L k) ^ (-1 : ℝ) * x ^ 2 +
      (1 + freqSq L k) ^ (1 : ℝ) * y ^ 2) / 2 := by
    have h0 : 0 ≤ (s1 * x - s2 * y) ^ 2 := sq_nonneg _
    rw [sub_sq, mul_pow, mul_pow, hs1sq, hs2sq] at h0
    have hm : 2 * (s1 * x) * (s2 * y) = 2 * (s1 * s2) * (x * y) := by ring
    rw [hm, hs12, mul_one] at h0; linarith
  exact (mul_le_mul_of_nonneg_left (add_le_add (hy _ _) (hy _ _)) (boxVol_pos L).le).trans_eq
    (by ring)

/-- Canonical `H⁻¹`--`H¹` sesquilinear duality pairing on `PeriodicVecField2D`. -/
def dualPairH1 {L : Fin 2 → ℝ} (f : PeriodicVecField2D L (-1))
    (w : PeriodicVecField2D L 1) : ℂ :=
  ∑' k : Fin 2 → ℤ, (boxVol L : ℂ) *
    (starRingEnd ℂ ((f 0).coeff k) * (w 0).coeff k + starRingEnd ℂ ((f 1).coeff k) * (w 1).coeff k)

theorem dualPairH1_def {L : Fin 2 → ℝ} (f : PeriodicVecField2D L (-1))
    (w : PeriodicVecField2D L 1) :
    dualPairH1 f w = ∑' k : Fin 2 → ℤ, (boxVol L : ℂ) *
      (starRingEnd ℂ ((f 0).coeff k) * (w 0).coeff k +
        starRingEnd ℂ ((f 1).coeff k) * (w 1).coeff k) := by rfl

theorem dualPairH1_inclusionVec_left {L : Fin 2 → ℝ} (g : PeriodicVecField2D L 0)
    (w : PeriodicVecField2D L 1) :
    dualPairH1 (inclusionVec2D (by norm_num : (-1 : ℝ) ≤ 0) g) w =
      ⟪g, inclusionVec2D (by norm_num : (0 : ℝ) ≤ 1) w⟫_ℂ :=
  ((hasSum_vec2D_inner g (inclusionVec2D (by norm_num : (0 : ℝ) ≤ 1) w)).congr_fun fun _ ↦ by
    simp only [Real.rpow_zero, mul_one, inclusionVec2D_apply, inclusion_coeff]).tsum_eq

/-- Duality bound `‖⟨f, w⟩_{H⁻¹, H¹}‖ ≤ ‖f‖_{H⁻¹} ‖w‖_{H¹}`. -/
theorem norm_dualPairH1_le {L : Fin 2 → ℝ} (f : PeriodicVecField2D L (-1))
    (w : PeriodicVecField2D L 1) : ‖dualPairH1 f w‖ ≤ ‖f‖ * ‖w‖ := by
  by_cases hf : ‖f‖ = 0
  · rw [norm_eq_zero.1 hf]; simp [dualPairH1_def]
  · by_cases hw : ‖w‖ = 0
    · rw [norm_eq_zero.1 hw]; simp [dualPairH1_def]
    · have hf_pos : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg f) (Ne.symm hf)
      have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw)
      let t := Real.sqrt (‖w‖ / ‖f‖)
      have ht_pos : 0 < t := Real.sqrt_pos.2 (div_pos hw_pos hf_pos)
      have hscale : dualPairH1 (t • f) (t⁻¹ • w) = dualPairH1 f w := by
        simp only [dualPairH1_def, PiLp.smul_apply, real_smul_coeff, map_mul,
          Complex.conj_ofReal]
        refine tsum_congr fun k ↦ ?_
        have h1 : (t : ℂ) * ((t⁻¹ : ℝ) : ℂ) = 1 := by
          rw [Complex.ofReal_inv, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 ht_pos.ne')]
        linear_combination (boxVol L : ℂ) *
          (starRingEnd ℂ ((f 0).coeff k) * (w 0).coeff k +
            starRingEnd ℂ ((f 1).coeff k) * (w 1).coeff k) * h1
      rw [← hscale, dualPairH1_def]
      have hsum : Summable fun k : Fin 2 → ℤ ↦ ‖(boxVol L : ℂ) *
          (starRingEnd ℂ (((t • f) 0).coeff k) * ((t⁻¹ • w) 0).coeff k +
            starRingEnd ℂ (((t • f) 1).coeff k) * ((t⁻¹ • w) 1).coeff k)‖ :=
        (((hasSum_vec2D_norm_sq (t • f)).summable.add
          (hasSum_vec2D_norm_sq (t⁻¹ • w)).summable).div_const 2).of_nonneg_of_le
          (fun _ ↦ norm_nonneg _) (dualPair_term_le (t • f) (t⁻¹ • w))
      refine (norm_tsum_le_tsum_norm hsum).trans ?_
      refine (hasSum_le (dualPair_term_le (t • f) (t⁻¹ • w)) hsum.hasSum
        (((hasSum_vec2D_norm_sq (t • f)).add
          (hasSum_vec2D_norm_sq (t⁻¹ • w))).div_const 2)).trans_eq ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ht_pos.le,
        Real.norm_of_nonneg (inv_nonneg.2 ht_pos.le), mul_pow, mul_pow, inv_pow,
        Real.sq_sqrt (div_nonneg hw_pos.le hf_pos.le)]
      field_simp [hf_pos.ne', hw_pos.ne']; ring

/-- Weak convective operator `B(u, v) = div(u ⊗ v) : H¹(Ω)² × H¹(Ω)² → H⁻¹(Ω)²`. -/
def weakConvectDual2D (u v : PeriodicVecField2D L 1) : PeriodicVecField2D L (-1) :=
  WithLp.toLp 2 fun i ↦ ∑ j : Fin 2, partialDeriv2D L j (-1)
    (inclusion (by norm_num : (-1 : ℝ) + 1 ≤ 0) (mulH1ToL2 L hL (u j) (v i)))

theorem weakConvectDual2D_def (u v : PeriodicVecField2D L 1) :
    weakConvectDual2D L hL u v = WithLp.toLp 2 fun i ↦ ∑ j : Fin 2, partialDeriv2D L j (-1)
      (inclusion (by norm_num : (-1 : ℝ) + 1 ≤ 0) (mulH1ToL2 L hL (u j) (v i))) := by rfl

@[simp] theorem weakConvectDual2D_apply (u v : PeriodicVecField2D L 1) (i : Fin 2) :
    weakConvectDual2D L hL u v i = ∑ j : Fin 2, partialDeriv2D L j (-1)
      (inclusion (by norm_num : (-1 : ℝ) + 1 ≤ 0) (mulH1ToL2 L hL (u j) (v i))) := by rfl

@[grind =] theorem weakConvectDual2D_coeff (u v : PeriodicVecField2D L 1)
    (i : Fin 2) (k : Fin 2 → ℤ) :
    ((weakConvectDual2D L hL u v) i).coeff k =
      ∑ j : Fin 2, Complex.I * (freq L k j : ℂ) * (mulH1ToL2 L hL (u j) (v i)).coeff k := by
  simp only [weakConvectDual2D_apply, sum_coeff, partialDeriv2D_coeff, inclusion_coeff]

theorem isRealVec_weakConvectDual2D {u v : PeriodicVecField2D L 1} (hu : IsRealVec2D u)
    (hv : IsRealVec2D v) : IsRealVec2D (weakConvectDual2D L hL u v) :=
  (isRealVec2D_iff_conj _).2 fun i ↦ by
    have hu' := (isRealVec2D_iff_conj _).1 hu
    have hv' := (isRealVec2D_iff_conj _).1 hv
    have hm (j : Fin 2) :
        conj (inclusion (by norm_num : (-1 : ℝ) + 1 ≤ 0) (mulH1ToL2 L hL (u j) (v i))) =
        inclusion (by norm_num : (-1 : ℝ) + 1 ≤ 0) (mulH1ToL2 L hL (u j) (v i)) := by
      ext k
      have h := congrArg (fun f : PeriodicBoxSobolev L 0 ↦ f.coeff k)
        (show conj (mulH1ToL2 L hL (u j) (v i)) = mulH1ToL2 L hL (u j) (v i) by
          rw [conj_mulH1ToL2, hu' j, hv' i])
      simpa [conj_coeff] using h
    rw [weakConvectDual2D_apply, Fin.sum_univ_two, conj_add, conj_partialDeriv2D,
      conj_partialDeriv2D, hm 0, hm 1]

theorem isZeroMeanVec_weakConvectDual2D (u v : PeriodicVecField2D L 1) :
    IsZeroMeanVec2D (weakConvectDual2D L hL u v) :=
  (isZeroMeanVec2D_iff _).2 ⟨by simp, by simp⟩

/-- Sharp Ladyzhenskaya `H⁻¹` bound on `weakConvectDual2D`. -/
theorem norm_weakConvectDual2D_le (u v : PeriodicVecField2D L 1) :
    ‖weakConvectDual2D L hL u v‖ ≤ ladyzhenskayaConst L *
      Real.sqrt (‖inclusionVec2D (by norm_num : (0 : ℝ) ≤ 1) u‖ * ‖u‖) *
      Real.sqrt (‖inclusionVec2D (by norm_num : (0 : ℝ) ≤ 1) v‖ * ‖v‖) := by
  have hcomp (i : Fin 2) : ‖weakConvectDual2D L hL u v i‖ ^ 2 ≤
      ‖mulH1ToL2 L hL (u 0) (v i)‖ ^ 2 + ‖mulH1ToL2 L hL (u 1) (v i)‖ ^ 2 := by
    refine hasSum_le (fun k ↦ ?_) (hasSum_norm_sq _)
      ((hasSum_norm_sq (mulH1ToL2 L hL (u 0) (v i))).add
        (hasSum_norm_sq (mulH1ToL2 L hL (u 1) (v i))))
    simp only [Real.rpow_zero, mul_one, weakConvectDual2D_coeff, Fin.sum_univ_two]
    have hp : 0 < 1 + freqSq L k := by linarith [freqSq_nonneg L k]
    have htri : ‖Complex.I * (freq L k 0 : ℂ) * (mulH1ToL2 L hL (u 0) (v i)).coeff k +
          Complex.I * (freq L k 1 : ℂ) * (mulH1ToL2 L hL (u 1) (v i)).coeff k‖ ≤
        |freq L k 0| * ‖(mulH1ToL2 L hL (u 0) (v i)).coeff k‖ +
          |freq L k 1| * ‖(mulH1ToL2 L hL (u 1) (v i)).coeff k‖ := by
      refine (norm_add_le _ _).trans ?_
      simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, le_refl]
    have hcs : (|freq L k 0| * ‖(mulH1ToL2 L hL (u 0) (v i)).coeff k‖ +
          |freq L k 1| * ‖(mulH1ToL2 L hL (u 1) (v i)).coeff k‖) ^ 2 ≤
        freqSq L k * (‖(mulH1ToL2 L hL (u 0) (v i)).coeff k‖ ^ 2 +
          ‖(mulH1ToL2 L hL (u 1) (v i)).coeff k‖ ^ 2) := by
      rw [freqSq_def, Fin.sum_univ_two]
      nlinarith [sq_abs (freq L k 0), sq_abs (freq L k 1),
        sq_nonneg (|freq L k 0| * ‖(mulH1ToL2 L hL (u 1) (v i)).coeff k‖ -
          |freq L k 1| * ‖(mulH1ToL2 L hL (u 0) (v i)).coeff k‖)]
    have hinv : (1 + freqSq L k) ^ (-1 : ℝ) * freqSq L k ≤ 1 := by
      rw [Real.rpow_neg_one, inv_mul_eq_div, div_le_one hp]; linarith
    have hsq := (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs
    have hnn : 0 ≤ boxVol L * (‖(mulH1ToL2 L hL (u 0) (v i)).coeff k‖ ^ 2 +
        ‖(mulH1ToL2 L hL (u 1) (v i)).coeff k‖ ^ 2) :=
      mul_nonneg (boxVol_pos L).le (add_nonneg (sq_nonneg _) (sq_nonneg _))
    have h1 := mul_le_mul_of_nonneg_left hsq
      (mul_nonneg (boxVol_pos L).le (Real.rpow_nonneg hp.le (-1 : ℝ)))
    have h2 := mul_le_mul_of_nonneg_right hinv hnn
    linarith
  have hC := ladyzhenskayaConst_nonneg L
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  have hsum : ‖weakConvectDual2D L hL u v 0‖ ^ 2 + ‖weakConvectDual2D L hL u v 1‖ ^ 2 ≤
      ∑ i : Fin 2, ∑ j : Fin 2, ‖mulH1ToL2 L hL (u j) (v i)‖ ^ 2 := by
    simp only [Fin.sum_univ_two]; linarith [hcomp 0, hcomp 1]
  exact (hsum.trans (sum_mulH1ToL2_norm_sq_le L hL u v)).trans_eq (by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)])

/-- `H⁻¹`--`H¹` duality representation of `weakConvectForm2D`. -/
theorem re_dualPairH1_weakConvectDual2D (u v w : PeriodicVecField2D L 1) :
    (dualPairH1 (weakConvectDual2D L hL u v) w).re = weakConvectForm2D L hL u v w := by
  have hterm (i j : Fin 2) : HasSum (fun k : Fin 2 → ℤ ↦ (boxVol L : ℂ) *
        starRingEnd ℂ (Complex.I * (freq L k j : ℂ) * (mulH1ToL2 L hL (u j) (v i)).coeff k) *
        (w i).coeff k)
      (-⟪mulH1ToL2 L hL (u j) (v i),
        partialDeriv2D L j 0 (inclusion (by norm_num : (0 : ℝ) + 1 ≤ 1) (w i))⟫_ℂ) :=
    (hasSum_inner _ _).neg.congr_fun fun _ ↦ by
      simp only [Real.rpow_zero, mul_one, partialDeriv2D_coeff, inclusion_coeff, map_mul,
        Complex.conj_I, Complex.conj_ofReal]; ring
  have hpair : dualPairH1 (weakConvectDual2D L hL u v) w = -(∑ i : Fin 2, ∑ j : Fin 2,
      ⟪mulH1ToL2 L hL (u j) (v i),
        partialDeriv2D L j 0 (inclusion (by norm_num : (0 : ℝ) + 1 ≤ 1) (w i))⟫_ℂ) := by
    rw [dualPairH1_def]
    refine ((((hterm 0 0).add (hterm 0 1)).add ((hterm 1 0).add (hterm 1 1))).congr_fun
      fun _ ↦ ?_).tsum_eq.trans (by simp only [Fin.sum_univ_two]; ring)
    simp only [weakConvectDual2D_coeff, Fin.sum_univ_two, map_add]; ring
  rw [hpair, weakConvectForm2D_def, Complex.neg_re]; simp only [Complex.re_sum]

end Convection

/-! ### 3. Non-Degenerate Solenoidal Witness -/

section Witness

/-- Explicit nontrivial real, zero-mean, divergence-free 2D shear mode
`u(x) = (0, 2 cos(2π x₀ / L₀))` in `PeriodicVecField2D L s`. -/
def solenoidalWitness2D (L : Fin 2 → ℝ) (s : ℝ) : PeriodicVecField2D L s :=
  WithLp.toLp 2 ![0, single L s ![1, 0] 1 + single L s ![-1, 0] 1]

theorem solenoidalWitness2D_def (L : Fin 2 → ℝ) (s : ℝ) :
    solenoidalWitness2D L s =
      WithLp.toLp 2 ![0, single L s ![1, 0] 1 + single L s ![-1, 0] 1] := by rfl

theorem solenoidalWitness2D_ne_zero (L : Fin 2 → ℝ) (s : ℝ) : solenoidalWitness2D L s ≠ 0 := by
  intro h; have h1 := congrArg (fun u : PeriodicVecField2D L s ↦ (u 1).coeff ![1, 0]) h
  have hne : (![1, 0] : Fin 2 → ℤ) ≠ ![-1, 0] := fun e ↦ by have := congrFun e 0; norm_num at this
  simp [solenoidalWitness2D_def, hne] at h1

theorem isSolenoidal2D_solenoidalWitness2D (L : Fin 2 → ℝ) (s : ℝ) :
    IsSolenoidal2D (solenoidalWitness2D L s) := by
  have hneg : -(![1, 0] : Fin 2 → ℤ) = ![-1, 0] := by ext j; fin_cases j <;> rfl
  refine (isSolenoidal2D_iff _).2
    ⟨(isRealVec2D_iff _).2 fun i k ↦ ?_,
      (isZeroMeanVec2D_iff _).2 ⟨by simp [solenoidalWitness2D_def], ?_⟩,
      (isDivFreeCoeff2D_iff _).2 fun k ↦ ?_⟩
  · fin_cases i
    · simp [solenoidalWitness2D_def]
    · have h1 : (-k = ![1, 0]) ↔ (k = ![-1, 0]) := by rw [neg_eq_iff_eq_neg, hneg]
      have h2 : (-k = ![-1, 0]) ↔ (k = ![1, 0]) := by rw [neg_eq_iff_eq_neg, ← hneg, neg_neg]
      change ((single L s ![1, 0] 1 + single L s ![-1, 0] 1).coeff (-k)) =
        starRingEnd ℂ ((single L s ![1, 0] 1 + single L s ![-1, 0] 1).coeff k)
      simp only [add_coeff, single_coeff, h1, h2, map_add]; split_ifs <;> simp
  · have h01 : (0 : Fin 2 → ℤ) ≠ ![1, 0] := fun h ↦ by have := congrFun h 0; norm_num at this
    have h02 : (0 : Fin 2 → ℤ) ≠ ![-1, 0] := fun h ↦ by have := congrFun h 0; norm_num at this
    simp [solenoidalWitness2D_def, h01, h02]
  · change (freq L k 0 : ℂ) * (0 : PeriodicBoxSobolev L s).coeff k +
      (freq L k 1 : ℂ) * (single L s ![1, 0] 1 + single L s ![-1, 0] 1).coeff k = 0
    simp only [zero_coeff, MulZeroClass.mul_zero, zero_add, add_coeff, single_coeff]
    by_cases h1 : k = ![1, 0]
    · subst h1; simp [freq_def]
    · by_cases h2 : k = ![-1, 0]
      · subst h2; simp [freq_def]
      · simp [h1, h2]

theorem lerayProj2D_solenoidalWitness2D (L : Fin 2 → ℝ) (s : ℝ) :
    lerayProj2D L s (solenoidalWitness2D L s) = solenoidalWitness2D L s :=
  lerayProj2D_eq_self L s ((isSolenoidal2D_iff _).1 (isSolenoidal2D_solenoidalWitness2D L s)).2.1
    ((isSolenoidal2D_iff _).1 (isSolenoidal2D_solenoidalWitness2D L s)).2.2

end Witness

end PeriodicNavierStokes2D
