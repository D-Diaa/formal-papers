module

public import PaperLib.Probability.RandomMatrixUniversality.AiryFredholmCore
public import PaperLib.Probability.RandomMatrixUniversality.AiryGoeDet
public import PaperLib.Probability.RandomMatrixUniversality.AiryGoeIdentities

/-!
# Shifted Airy Hankel Iterates, Even Resolvent, and GOE Kernel Continuity

This module defines the shifted Airy Hankel kernel `airyHankelShift`, its iterates on `1`
(`airyHankelIterOne`), the Neumann series value `airyPhiZero`, and the even-order Neumann
resolvent `evenResolvent`, and proves their continuity, exponential decay bounds, semigroup
identities, and the joint continuity of the GOE Airy kernel components.
-/

open scoped BigOperators Topology
open MeasureTheory Set Filter

public section

noncomputable section

namespace ProbabilityTheory

/-- The shifted Airy Hankel kernel `B_s(x, y) = Ai(x + y + s)` on `(0, ∞)`. -/
def airyHankelShift (s x y : ℝ) : ℝ :=
  Real.airyAi (x + y + s)

/-- Definitional expansion of `ProbabilityTheory.airyHankelShift`. -/
theorem airyHankelShift_def (s x y : ℝ) :
    airyHankelShift s x y = Real.airyAi (x + y + s) := (rfl)

/-- Iterated action `(B_s^n 1)(x)` of the shifted Airy Hankel operator on `1`. -/
def airyHankelIterOne (s : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n + 1, x => ∫ y in Ioi (0 : ℝ), Real.airyAi (x + y + s) * airyHankelIterOne s n y

/-- Base case `airyHankelIterOne s 0 x = 1`. -/
@[simp]
theorem airyHankelIterOne_zero (s x : ℝ) : airyHankelIterOne s 0 x = 1 := (rfl)

/-- Recursive step for `ProbabilityTheory.airyHankelIterOne`. -/
theorem airyHankelIterOne_succ (s : ℝ) (n : ℕ) (x : ℝ) :
    airyHankelIterOne s (n + 1) x =
      ∫ y in Ioi (0 : ℝ), Real.airyAi (x + y + s) * airyHankelIterOne s n y := (rfl)

/-- Neumann series value `((I + B_s)⁻¹ 1)(0) = ∑' n, (-1)^n (B_s^n 1)(0)`. -/
def airyPhiZero (s : ℝ) : ℝ :=
  ∑' n : ℕ, (-1 : ℝ) ^ n * airyHankelIterOne s n 0

/-- Definitional expansion of `ProbabilityTheory.airyPhiZero`. -/
theorem airyPhiZero_def (s : ℝ) :
    airyPhiZero s = ∑' n : ℕ, (-1 : ℝ) ^ n * airyHankelIterOne s n 0 := (rfl)

/-- Even-order Neumann resolvent `-∑' m, B_s^{2m + 2}` inverting `I - B_s²` for large `s`. -/
def airyEvenResolvent (s x y : ℝ) : ℝ :=
  -∑' m : ℕ, kernelPow (volume.restrict (Ioi (0 : ℝ))) (airyHankelShift s) (2 * m + 1) x y

/-- Definitional expansion of `ProbabilityTheory.airyEvenResolvent`. -/
theorem airyEvenResolvent_def (s x y : ℝ) :
    airyEvenResolvent s x y =
      -∑' m : ℕ, kernelPow (volume.restrict (Ioi (0 : ℝ))) (airyHankelShift s) (2 * m + 1) x y :=
  (rfl)

private lemma continuous_deriv_airyAi_real' : Continuous (deriv Real.airyAi) := by
  have hre : deriv Real.airyAi = fun t : ℝ ↦ (deriv TauCeti.airyAi (t : ℂ)).re :=
    funext fun t ↦ by
      have hc := congrArg Complex.re (TauCeti.deriv_airyAi_ofReal t)
      rw [Complex.ofReal_re] at hc; exact hc.symm
  rw [hre]
  have hd : Differentiable ℂ (deriv TauCeti.airyAi) := fun z ↦
    ((TauCeti.differentiable_airyAi.differentiableOn.analyticOnNhd isOpen_univ).deriv z
      (Set.mem_univ z)).differentiableAt
  exact Complex.continuous_re.comp (hd.continuous.comp Complex.continuous_ofReal)

private lemma integral_Ioi_exp_neg' {a : ℝ} (ha : 0 < a) (x : ℝ) :
    ∫ u in Ioi x, Real.exp (-a * u) = Real.exp (-a * x) / a := by
  simpa [div_eq_mul_inv, mul_comm] using integral_exp_mul_Ioi (a := -a) (by linarith) x

private lemma integrableOn_Ioi_exp_bd {f : ℝ → ℝ} {C a : ℝ} (ha : 0 < a)
    (hm : AEStronglyMeasurable f (volume.restrict (Ioi (0 : ℝ))))
    (hbd : ∀ u > 0, |f u| ≤ C * Real.exp (-a * u)) : IntegrableOn f (Ioi (0 : ℝ)) :=
  ((integrableOn_exp_mul_Ioi (a := -a) (by linarith) 0).const_mul C).mono' hm
    ((ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ by
      rw [Real.norm_eq_abs]; exact hbd u hu.out)

private lemma abs_integral_Ioi_exp_bd {f : ℝ → ℝ} {C a : ℝ} (ha : 0 < a)
    (hm : AEStronglyMeasurable f (volume.restrict (Ioi (0 : ℝ))))
    (hbd : ∀ u > 0, |f u| ≤ C * Real.exp (-a * u)) :
    |∫ u in Ioi (0 : ℝ), f u| ≤ C / a := by
  have hint := integrableOn_Ioi_exp_bd ha hm hbd
  have h1 : |∫ u in Ioi (0 : ℝ), f u| ≤ ∫ u in Ioi (0 : ℝ), |f u| := by
    simpa [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (μ := volume.restrict (Ioi (0 : ℝ))) f
  have h2 : ∫ u in Ioi (0 : ℝ), |f u| ≤ ∫ u in Ioi (0 : ℝ), C * Real.exp (-a * u) :=
    setIntegral_mono_on hint.abs
      ((integrableOn_exp_mul_Ioi (a := -a) (by linarith) 0).const_mul C)
      measurableSet_Ioi fun u hu ↦ hbd u hu.out
  calc |∫ u in Ioi (0 : ℝ), f u| ≤ ∫ u in Ioi (0 : ℝ), C * Real.exp (-a * u) := h1.trans h2
    _ = C / a := by rw [integral_const_mul, integral_Ioi_exp_neg' ha 0]; simp [div_eq_mul_inv]

private lemma prod_ball_coords {p q : ℝ × ℝ} (hq : q ∈ Metric.ball p 1) :
    p.1 - 1 ≤ q.1 ∧ p.2 - 1 ≤ q.2 := by
  have h := Metric.mem_ball.mp hq
  rw [Prod.dist_eq] at h
  have h1 : |q.1 - p.1| < 1 := by simpa [Real.dist_eq] using (le_max_left _ _).trans_lt h
  have h2 : |q.2 - p.2| < 1 := by simpa [Real.dist_eq] using (le_max_right _ _).trans_lt h
  exact ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h2).1]⟩

/-- Continuity and exponential decay bounds for `airyHankelIterOne`. -/
theorem airyHankelIterOne_bound {C s : ℝ} (hC : 0 < C)
    (hbd : ∀ t : ℝ, |Real.airyAi t| ≤ C * Real.exp (-t)) (n : ℕ) :
    Continuous (airyHankelIterOne s n) ∧
      (∀ x ≥ 0, |airyHankelIterOne s n x| ≤ (C * Real.exp (-s)) ^ n) ∧
      (∀ m : ℕ, n = m + 1 → ∀ x : ℝ,
        |airyHankelIterOne s n x| ≤ (C * Real.exp (-s)) ^ n * Real.exp (-x)) := by
  induction n with
  | zero => refine ⟨continuous_const, fun _ _ ↦ by simp, fun _ h ↦ by omega⟩
  | succ n ih =>
    rcases ih with ⟨hcont_n, hbd_n, _⟩
    have hcont_y : ∀ x : ℝ, Continuous fun y : ℝ ↦
        Real.airyAi (x + y + s) * airyHankelIterOne s n y := fun x ↦
      (Real.continuous_airyAi.comp ((continuous_const.add continuous_id).add continuous_const)).mul
        hcont_n
    have hbd_prod : ∀ x y : ℝ, 0 ≤ y →
        |Real.airyAi (x + y + s) * airyHankelIterOne s n y| ≤
          ((C * Real.exp (-s)) ^ (n + 1) * Real.exp (-x)) * Real.exp (-y) := fun x y hy ↦ by
      rw [abs_mul]
      have hA : |Real.airyAi (x + y + s)| ≤ C * Real.exp (-s) * Real.exp (-x) * Real.exp (-y) :=
        (hbd _).trans_eq (by
          rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring)
      calc _ ≤ (C * Real.exp (-s) * Real.exp (-x) * Real.exp (-y)) * (C * Real.exp (-s)) ^ n :=
            mul_le_mul hA (hbd_n y hy) (abs_nonneg _) (by positivity)
        _ = _ := by rw [pow_succ]; ring
    have hcont_succ : Continuous (airyHankelIterOne s (n + 1)) :=
      continuous_iff_continuousAt.mpr fun x ↦ by
        have hfun : airyHankelIterOne s (n + 1) = fun u ↦
            ∫ y in Ioi (0 : ℝ), Real.airyAi (u + y + s) * airyHankelIterOne s n y :=
          funext fun u ↦ airyHankelIterOne_succ s n u
        rw [hfun]
        exact continuousAt_of_dominated
          (bound := fun y ↦ ((C * Real.exp (-s)) ^ (n + 1) * Real.exp (-(x - 1))) * Real.exp (-y))
          (Eventually.of_forall fun u ↦ (hcont_y u).aestronglyMeasurable)
          (Filter.eventually_of_mem (Metric.ball_mem_nhds x zero_lt_one) fun u hu ↦
            (ae_restrict_mem measurableSet_Ioi).mono fun y hy ↦ by
              have hux : x - 1 ≤ u := by
                have := Metric.mem_ball.mp hu; rw [Real.dist_eq] at this
                linarith [(abs_lt.mp this).1]
              rw [Real.norm_eq_abs]
              have he : Real.exp (-u) ≤ Real.exp (-(x - 1)) := Real.exp_le_exp.mpr (by linarith)
              exact (hbd_prod u y hy.out.le).trans (by gcongr))
          (by simpa [neg_one_mul] using
            (integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0).const_mul _)
          (Eventually.of_forall fun y ↦
            ((Real.continuous_airyAi.comp
              ((continuous_id.add continuous_const).add continuous_const)).mul
              continuous_const).continuousAt)
    have hbd_all : ∀ x : ℝ, |airyHankelIterOne s (n + 1) x| ≤
        (C * Real.exp (-s)) ^ (n + 1) * Real.exp (-x) := fun x ↦ by
      rw [airyHankelIterOne_succ]
      simpa using abs_integral_Ioi_exp_bd zero_lt_one (hcont_y x).aestronglyMeasurable
        (C := (C * Real.exp (-s)) ^ (n + 1) * Real.exp (-x)) fun y hy ↦ by
          rw [show (-1 : ℝ) * y = -y by ring]; exact hbd_prod x y hy.le
    refine ⟨hcont_succ, fun x hx ↦ (hbd_all x).trans
      (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by linarith))),
      fun _ _ x ↦ hbd_all x⟩

/-- First iterate `airyHankelIterOne s 1 x = ∫_{x + s}^∞ Ai(u) du`. -/
theorem airyHankelIterOne_one (s x : ℝ) :
    airyHankelIterOne s 1 x = ∫ u in Ioi (x + s), Real.airyAi u := by
  rw [airyHankelIterOne_succ]; simp only [airyHankelIterOne_zero, mul_one]
  have h := (measurePreserving_add_right (volume : Measure ℝ) (x + s)).setIntegral_preimage_emb
    (measurableEmbedding_addRight (x + s)) Real.airyAi (Ioi (x + s))
  have hpre : (fun y : ℝ ↦ y + (x + s)) ⁻¹' Ioi (x + s) = Ioi (0 : ℝ) := by ext y; simp
  rw [hpre] at h; rw [← h]
  exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by congr 1; ring

/-- Second iterate at `0`: `airyHankelIterOne s 2 0 = (1/2) (∫_s^∞ Ai(u) du)²`. -/
theorem airyHankelIterOne_two_zero (s : ℝ) :
    airyHankelIterOne s 2 0 = (1 / 2 : ℝ) * (∫ u in Ioi s, Real.airyAi u) ^ 2 := by
  rw [airyHankelIterOne_succ]; simp_rw [zero_add, airyHankelIterOne_one]
  exact integral_airyPsi_mul_airyAi s

/-- Continuity and exponential factorized bounds for iterated powers of `airyHankelShift s`. -/
theorem kernelPow_airyHankel_bound {C s : ℝ} (hC : 0 < C)
    (hbd : ∀ t : ℝ, |Real.airyAi t| ≤ C * Real.exp (-t)) (m : ℕ) :
    Continuous (Function.uncurry (kernelPow (volume.restrict (Ioi (0 : ℝ)))
      (airyHankelShift s) m)) ∧
      ∀ x y : ℝ, |kernelPow (volume.restrict (Ioi (0 : ℝ))) (airyHankelShift s) m x y| ≤
        (C * Real.exp (-s)) ^ (m + 1) * Real.exp (-x) * Real.exp (-y) := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  induction m with
  | zero =>
    have hfun : Function.uncurry (kernelPow μ (airyHankelShift s) 0) =
        fun p : ℝ × ℝ ↦ Real.airyAi (p.1 + p.2 + s) :=
      funext fun ⟨x, y⟩ ↦ by rw [Function.uncurry_apply_pair, kernelPow_zero, airyHankelShift_def]
    refine ⟨hfun ▸ Real.continuous_airyAi.comp
      ((continuous_fst.add continuous_snd).add continuous_const), fun x y ↦ ?_⟩
    rw [kernelPow_zero, airyHankelShift_def, pow_one]
    exact (hbd _).trans_eq (by
      rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring)
  | succ m ih =>
    rcases ih with ⟨hcont_m, hbd_m⟩
    have hbd_prod : ∀ x y z : ℝ,
        |kernelPow μ (airyHankelShift s) m x z * airyHankelShift s z y| ≤
          ((C * Real.exp (-s)) ^ (m + 2) * Real.exp (-x) * Real.exp (-y)) * Real.exp (-2 * z) :=
      fun x y z ↦ by
        rw [abs_mul, airyHankelShift_def]
        have hB : |Real.airyAi (z + y + s)| ≤ C * Real.exp (-s) * Real.exp (-y) * Real.exp (-z) :=
          (hbd _).trans_eq (by
            rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring)
        have hex : Real.exp (-z) * Real.exp (-z) = Real.exp (-2 * z) := by
          rw [← Real.exp_add]; congr 1; ring
        calc _ ≤ ((C * Real.exp (-s)) ^ (m + 1) * Real.exp (-x) * Real.exp (-z)) *
              (C * Real.exp (-s) * Real.exp (-y) * Real.exp (-z)) :=
              mul_le_mul (hbd_m x z) hB (abs_nonneg _) (by positivity)
          _ = ((C * Real.exp (-s)) ^ (m + 1) * (C * Real.exp (-s)) *
                Real.exp (-x) * Real.exp (-y)) * (Real.exp (-z) * Real.exp (-z)) := by ring
          _ = _ := by rw [← pow_succ, hex]
    have hcont_z : ∀ p : ℝ × ℝ, Continuous fun z : ℝ ↦
        kernelPow μ (airyHankelShift s) m p.1 z * airyHankelShift s z p.2 := fun p ↦
      (hcont_m.comp (continuous_const.prodMk continuous_id)).mul
        (Real.continuous_airyAi.comp ((continuous_id.add continuous_const).add continuous_const))
    have hcont_succ : Continuous (Function.uncurry (kernelPow μ (airyHankelShift s) (m + 1))) :=
      continuous_iff_continuousAt.mpr fun p ↦ by
        have hfun : Function.uncurry (kernelPow μ (airyHankelShift s) (m + 1)) =
            fun q : ℝ × ℝ ↦ ∫ z in Ioi (0 : ℝ),
              kernelPow μ (airyHankelShift s) m q.1 z * airyHankelShift s z q.2 :=
          funext fun ⟨x, y⟩ ↦ by rw [Function.uncurry_apply_pair, kernelPow_succ, kernelMul_def]
        rw [hfun]
        exact continuousAt_of_dominated
          (bound := fun z ↦ ((C * Real.exp (-s)) ^ (m + 2) * Real.exp (-(p.1 - 1)) *
            Real.exp (-(p.2 - 1))) * Real.exp (-2 * z))
          (Eventually.of_forall fun q ↦ (hcont_z q).aestronglyMeasurable)
          (Filter.eventually_of_mem (Metric.ball_mem_nhds p zero_lt_one) fun q hq ↦
            Eventually.of_forall fun z ↦ by
              obtain ⟨hq1, hq2⟩ := prod_ball_coords hq
              rw [Real.norm_eq_abs]
              have he1 : Real.exp (-q.1) ≤ Real.exp (-(p.1 - 1)) :=
                Real.exp_le_exp.mpr (by linarith)
              have he2 : Real.exp (-q.2) ≤ Real.exp (-(p.2 - 1)) :=
                Real.exp_le_exp.mpr (by linarith)
              exact (hbd_prod q.1 q.2 z).trans (by gcongr))
          ((integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0).const_mul _)
          (Eventually.of_forall fun z ↦
            ((hcont_m.comp (continuous_fst.prodMk continuous_const)).mul
              (Real.continuous_airyAi.comp
                ((continuous_const.add continuous_snd).add continuous_const))).continuousAt)
    refine ⟨hcont_succ, fun x y ↦ ?_⟩
    rw [kernelPow_succ, kernelMul_def]
    have h := abs_integral_Ioi_exp_bd (by norm_num : (0 : ℝ) < 2)
      (hcont_z (x, y)).aestronglyMeasurable
      (C := (C * Real.exp (-s)) ^ (m + 2) * Real.exp (-x) * Real.exp (-y))
      fun z _ ↦ hbd_prod x y z
    have hnn : 0 ≤ (C * Real.exp (-s)) ^ (m + 2) * Real.exp (-x) * Real.exp (-y) := by positivity
    linarith

/-- Associativity `B_s * B_s^{m + 1} = B_s^{m + 2}` for `kernelPow` of `airyHankelShift`. -/
theorem kernelMul_airyHankel_kernelPow (s : ℝ) (m : ℕ) (x y : ℝ) :
    kernelMul (volume.restrict (Ioi (0 : ℝ))) (airyHankelShift s)
        (kernelPow (volume.restrict (Ioi (0 : ℝ))) (airyHankelShift s) m) x y =
      kernelPow (volume.restrict (Ioi (0 : ℝ))) (airyHankelShift s) (m + 1) x y := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  obtain ⟨C, hC, hbd0⟩ := abs_airyAi_le_exp_mul (σ := 1) zero_lt_one
  have hbd : ∀ t : ℝ, |Real.airyAi t| ≤ C * Real.exp (-t) := fun t ↦ by simpa using hbd0 t
  induction m generalizing x y with
  | zero => rw [kernelPow_succ, kernelPow_zero]
  | succ m ih =>
    obtain ⟨hcm, hbm⟩ := kernelPow_airyHankel_bound (s := s) hC hbd m
    rw [kernelMul_def]
    have h_inner : ∀ z : ℝ, kernelPow μ (airyHankelShift s) (m + 1) z y =
        ∫ w in Ioi (0 : ℝ), kernelPow μ (airyHankelShift s) m z w * airyHankelShift s w y :=
      fun z ↦ by rw [kernelPow_succ, kernelMul_def]
    have hfun : (fun z ↦ airyHankelShift s x z * kernelPow μ (airyHankelShift s) (m + 1) z y) =
        fun z ↦ ∫ w in Ioi (0 : ℝ),
          airyHankelShift s x z * (kernelPow μ (airyHankelShift s) m z w * airyHankelShift s w y) :=
      funext fun z ↦ by rw [h_inner z, ← integral_const_mul]
    rw [hfun]
    have hint : Integrable (fun p : ℝ × ℝ ↦
        airyHankelShift s x p.1 * (kernelPow μ (airyHankelShift s) m p.1 p.2 *
          airyHankelShift s p.2 y)) (μ.prod μ) :=
      (((integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0).const_mul
        (C * Real.exp (-s) * Real.exp (-x))).mul_prod
        ((integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0).const_mul
          ((C * Real.exp (-s)) ^ (m + 2) * Real.exp (-y)))).mono'
        ((Real.continuous_airyAi.comp
          ((continuous_const.add continuous_fst).add continuous_const)).mul
          ((hcm.comp (continuous_fst.prodMk continuous_snd)).mul
            (Real.continuous_airyAi.comp
              ((continuous_snd.add continuous_const).add continuous_const)))).aestronglyMeasurable
        (Eventually.of_forall fun p ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, airyHankelShift_def, airyHankelShift_def]
          have h1 : |Real.airyAi (x + p.1 + s)| ≤
              C * Real.exp (-s) * Real.exp (-x) * Real.exp (-p.1) :=
            (hbd _).trans_eq (by
              rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring)
          have h2 : |Real.airyAi (p.2 + y + s)| ≤
              C * Real.exp (-s) * Real.exp (-y) * Real.exp (-p.2) :=
            (hbd _).trans_eq (by
              rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring)
          have ex1 : Real.exp (-p.1) * Real.exp (-p.1) = Real.exp (-2 * p.1) := by
            rw [← Real.exp_add]; congr 1; ring
          have ex2 : Real.exp (-p.2) * Real.exp (-p.2) = Real.exp (-2 * p.2) := by
            rw [← Real.exp_add]; congr 1; ring
          calc _ ≤ (C * Real.exp (-s) * Real.exp (-x) * Real.exp (-p.1)) *
                (((C * Real.exp (-s)) ^ (m + 1) * Real.exp (-p.1) * Real.exp (-p.2)) *
                  (C * Real.exp (-s) * Real.exp (-y) * Real.exp (-p.2))) :=
                mul_le_mul h1 (mul_le_mul (hbm p.1 p.2) h2 (abs_nonneg _) (by positivity))
                  (by positivity) (by positivity)
            _ = (C * Real.exp (-s) * Real.exp (-x) * (Real.exp (-p.1) * Real.exp (-p.1))) *
                ((C * Real.exp (-s)) ^ (m + 1) * (C * Real.exp (-s)) * Real.exp (-y) *
                  (Real.exp (-p.2) * Real.exp (-p.2))) := by ring
            _ = _ := by rw [ex1, ex2, ← pow_succ])
    rw [integral_integral_swap hint]
    have hstep : ∀ w : ℝ, ∫ z in Ioi (0 : ℝ),
        airyHankelShift s x z * (kernelPow μ (airyHankelShift s) m z w * airyHankelShift s w y) =
        kernelPow μ (airyHankelShift s) (m + 1) x w * airyHankelShift s w y := fun w ↦ by
      have hrw : (fun z : ℝ ↦
          airyHankelShift s x z * (kernelPow μ (airyHankelShift s) m z w * airyHankelShift s w y)) =
          fun z ↦ (airyHankelShift s x z * kernelPow μ (airyHankelShift s) m z w) *
            airyHankelShift s w y := funext fun _ ↦ by ring
      rw [hrw, integral_mul_const, ← kernelMul_def, ih x w]
    simp_rw [hstep]; rw [← kernelMul_def, ← kernelPow_succ]

/-- Symmetry `B_s^{m + 1}(x, y) = B_s^{m + 1}(y, x)`. -/
theorem kernelPow_airyHankel_symm (s : ℝ) (m : ℕ) (x y : ℝ) :
    kernelPow (volume.restrict (Ioi (0 : ℝ))) (airyHankelShift s) m x y =
      kernelPow (volume.restrict (Ioi (0 : ℝ))) (airyHankelShift s) m y x := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  induction m generalizing x y with
  | zero =>
    rw [kernelPow_zero, airyHankelShift_def, airyHankelShift_def, add_comm x y]
  | succ m ih =>
    calc kernelPow μ (airyHankelShift s) (m + 1) x y
        = ∫ z in Ioi (0 : ℝ),
            kernelPow μ (airyHankelShift s) m x z * airyHankelShift s z y := by
          rw [kernelPow_succ, kernelMul_def]
      _ = ∫ z in Ioi (0 : ℝ),
            airyHankelShift s y z * kernelPow μ (airyHankelShift s) m z x :=
          setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by
            rw [ih x z, airyHankelShift_def, airyHankelShift_def, add_comm z y, mul_comm]
      _ = kernelMul μ (airyHankelShift s) (kernelPow μ (airyHankelShift s) m) y x :=
          (kernelMul_def _ _ _ _ _).symm
      _ = kernelPow μ (airyHankelShift s) (m + 1) y x :=
          kernelMul_airyHankel_kernelPow s m y x

/-- Semigroup action `∫_0^∞ B_s^{m + 1}(x, y) (B_s^n 1)(y) dy = (B_s^{m + 1 + n} 1)(x)`. -/
theorem integral_kernelPow_iterOne (s : ℝ) (m n : ℕ) (x : ℝ) :
    ∫ y in Ioi (0 : ℝ), kernelPow (volume.restrict (Ioi (0 : ℝ))) (airyHankelShift s) m x y *
        airyHankelIterOne s n y =
      airyHankelIterOne s (m + 1 + n) x := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  obtain ⟨C, hC, hbd0⟩ := abs_airyAi_le_exp_mul (σ := 1) zero_lt_one
  have hbd : ∀ t : ℝ, |Real.airyAi t| ≤ C * Real.exp (-t) := fun t ↦ by simpa using hbd0 t
  induction m generalizing n x with
  | zero =>
    simp_rw [kernelPow_zero, airyHankelShift_def, Nat.zero_add, Nat.add_comm 1 n]
    exact (airyHankelIterOne_succ s n x).symm
  | succ m ih =>
    obtain ⟨hcm, hbm⟩ := kernelPow_airyHankel_bound (s := s) hC hbd m
    obtain ⟨hcn, hbn, _⟩ := airyHankelIterOne_bound (s := s) hC hbd n
    have hpow : (fun y : ℝ ↦
          kernelPow μ (airyHankelShift s) (m + 1) x y * airyHankelIterOne s n y) =
        fun y ↦ ∫ z in Ioi (0 : ℝ),
          (kernelPow μ (airyHankelShift s) m x z * airyHankelShift s z y) *
            airyHankelIterOne s n y := funext fun y ↦ by
      rw [kernelPow_succ, kernelMul_def, ← integral_mul_const]
    rw [hpow]
    have hint : Integrable (fun p : ℝ × ℝ ↦
        (kernelPow μ (airyHankelShift s) m x p.2 * airyHankelShift s p.2 p.1) *
          airyHankelIterOne s n p.1) (μ.prod μ) :=
      (((integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0).const_mul
        ((C * Real.exp (-s)) ^ (n + 1))).mul_prod
        ((integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0).const_mul
          ((C * Real.exp (-s)) ^ (m + 1) * Real.exp (-x)))).mono'
        (((hcm.comp (continuous_const.prodMk continuous_snd)).mul
          (Real.continuous_airyAi.comp ((continuous_snd.add continuous_fst).add continuous_const))
          ).mul (hcn.comp continuous_fst)).aestronglyMeasurable
        (by
          have hae : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), p.1 ∈ Ioi (0 : ℝ) ∧ p.2 ∈ Ioi (0 : ℝ) := by
            rw [show μ.prod μ = (volume.prod volume).restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) from
              Measure.prod_restrict _ _]
            exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)
          refine hae.mono fun p hp ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_mul, airyHankelShift_def]
          have hB : |Real.airyAi (p.2 + p.1 + s)| ≤
              C * Real.exp (-s) * Real.exp (-p.1) * Real.exp (-p.2) :=
            (hbd _).trans_eq (by
              rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring)
          have hex : Real.exp (-p.2) * Real.exp (-p.2) = Real.exp (-2 * p.2) := by
            rw [← Real.exp_add]; congr 1; ring
          calc _ ≤ (((C * Real.exp (-s)) ^ (m + 1) * Real.exp (-x) * Real.exp (-p.2)) *
                (C * Real.exp (-s) * Real.exp (-p.1) * Real.exp (-p.2))) *
                (C * Real.exp (-s)) ^ n :=
                mul_le_mul (mul_le_mul (hbm x p.2) hB (abs_nonneg _) (by positivity))
                  (hbn p.1 hp.1.le) (abs_nonneg _) (by positivity)
            _ = ((C * Real.exp (-s)) ^ n * (C * Real.exp (-s)) * Real.exp (-1 * p.1)) *
                ((C * Real.exp (-s)) ^ (m + 1) * Real.exp (-x) *
                  (Real.exp (-p.2) * Real.exp (-p.2))) := by rw [neg_one_mul]; ring
            _ = _ := by rw [← pow_succ, hex])
    rw [integral_integral_swap hint]
    have hinner : ∀ z : ℝ, ∫ y in Ioi (0 : ℝ),
        (kernelPow μ (airyHankelShift s) m x z * airyHankelShift s z y) * airyHankelIterOne s n y =
        kernelPow μ (airyHankelShift s) m x z * airyHankelIterOne s (n + 1) z := fun z ↦ by
      simp_rw [mul_assoc, integral_const_mul, airyHankelShift_def, ← airyHankelIterOne_succ]
    simp_rw [hinner]
    rw [ih (n := n + 1) x]; congr 1; omega

/-- Inner product `∫_0^∞ B_s^{m + 1}(x, 0) (B_s^n 1)(x) dx = (B_s^{m + 1 + n} 1)(0)`. -/
theorem integral_kernelPow_zero_iterOne (s : ℝ) (m n : ℕ) :
    ∫ x in Ioi (0 : ℝ), kernelPow (volume.restrict (Ioi (0 : ℝ))) (airyHankelShift s) m x 0 *
        airyHankelIterOne s n x =
      airyHankelIterOne s (m + 1 + n) 0 := by
  have hrw : (fun x : ℝ ↦ kernelPow (volume.restrict (Ioi (0 : ℝ))) (airyHankelShift s) m x 0 *
      airyHankelIterOne s n x) =
      fun x ↦ kernelPow (volume.restrict (Ioi (0 : ℝ))) (airyHankelShift s) m 0 x *
        airyHankelIterOne s n x := funext fun x ↦ by rw [kernelPow_airyHankel_symm]
  rw [hrw]; exact integral_kernelPow_iterOne s m n 0

/-- Semigroup multiplication `B_s^{a + 1} * B_s^{b + 1} = B_s^{a + b + 2}` on `(0, ∞)`. -/
theorem kernelMul_kernelPow_airyHankel (s : ℝ) (a b : ℕ) (x y : ℝ) :
    kernelMul (volume.restrict (Ioi (0 : ℝ)))
      (kernelPow (volume.restrict (Ioi (0 : ℝ))) (airyHankelShift s) a)
      (kernelPow (volume.restrict (Ioi (0 : ℝ))) (airyHankelShift s) b) x y =
      kernelPow (volume.restrict (Ioi (0 : ℝ))) (airyHankelShift s) (a + b + 1) x y := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  obtain ⟨C, hC, hbd0⟩ := abs_airyAi_le_exp_mul (σ := 1) zero_lt_one
  have hbd : ∀ t : ℝ, |Real.airyAi t| ≤ C * Real.exp (-t) := fun t ↦ by simpa using hbd0 t
  let r : ℝ := C * Real.exp (-s)
  induction b generalizing a x y with
  | zero => rw [kernelPow_zero, Nat.add_zero, ← kernelPow_succ]
  | succ b ihb =>
    have hrw1 : ∀ z, kernelPow μ (airyHankelShift s) (b + 1) z y =
        ∫ w in Ioi (0 : ℝ), kernelPow μ (airyHankelShift s) b z w * airyHankelShift s w y :=
      fun z ↦ by rw [kernelPow_succ, kernelMul_def]
    rw [kernelMul_def]
    have hfun : (fun z ↦ kernelPow μ (airyHankelShift s) a x z *
        kernelPow μ (airyHankelShift s) (b + 1) z y) = fun z ↦ ∫ w in Ioi (0 : ℝ),
        kernelPow μ (airyHankelShift s) a x z *
          (kernelPow μ (airyHankelShift s) b z w * airyHankelShift s w y) :=
      funext fun z ↦ by rw [hrw1 z, ← integral_const_mul]
    rw [hfun]
    have hp_int : Integrable (fun p : ℝ × ℝ ↦
        kernelPow μ (airyHankelShift s) a x p.1 *
          (kernelPow μ (airyHankelShift s) b p.1 p.2 * airyHankelShift s p.2 y)) (μ.prod μ) :=
      (((integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0).const_mul
        (r ^ (a + 1) * Real.exp (-x))).mul_prod
        ((integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0).const_mul
          (r ^ (b + 2) * Real.exp (-y)))).mono'
        (((kernelPow_airyHankel_bound (s := s) hC hbd a).1.comp
          (continuous_const.prodMk continuous_fst)).mul
          (((kernelPow_airyHankel_bound (s := s) hC hbd b).1.comp
            (continuous_fst.prodMk continuous_snd)).mul
            (Real.continuous_airyAi.comp
              ((continuous_snd.add continuous_const).add continuous_const)))).aestronglyMeasurable
        (Eventually.of_forall fun p ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, airyHankelShift_def]
          have hB : |Real.airyAi (p.2 + y + s)| ≤ r * Real.exp (-y) * Real.exp (-p.2) :=
            (hbd _).trans_eq (by
              rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring)
          have ex1 : Real.exp (-p.1) * Real.exp (-p.1) = Real.exp (-2 * p.1) := by
            rw [← Real.exp_add]; congr 1; ring
          have ex2 : Real.exp (-p.2) * Real.exp (-p.2) = Real.exp (-2 * p.2) := by
            rw [← Real.exp_add]; congr 1; ring
          calc _ ≤ (r ^ (a + 1) * Real.exp (-x) * Real.exp (-p.1)) *
                ((r ^ (b + 1) * Real.exp (-p.1) * Real.exp (-p.2)) *
                  (r * Real.exp (-y) * Real.exp (-p.2))) :=
                mul_le_mul ((kernelPow_airyHankel_bound (s := s) hC hbd a).2 x p.1)
                  (mul_le_mul ((kernelPow_airyHankel_bound (s := s) hC hbd b).2 p.1 p.2) hB
                    (abs_nonneg _) (by positivity)) (by positivity) (by positivity)
            _ = (r ^ (a + 1) * Real.exp (-x) * (Real.exp (-p.1) * Real.exp (-p.1))) *
                (r ^ (b + 1) * r * Real.exp (-y) * (Real.exp (-p.2) * Real.exp (-p.2))) := by ring
            _ = _ := by rw [← pow_succ, ex1, ex2])
    rw [integral_integral_swap hp_int]
    have hst : ∀ w, ∫ z in Ioi (0 : ℝ), kernelPow μ (airyHankelShift s) a x z *
        (kernelPow μ (airyHankelShift s) b z w * airyHankelShift s w y) =
        kernelPow μ (airyHankelShift s) (a + b + 1) x w * airyHankelShift s w y := fun w ↦ by
      have h' : (fun z ↦ kernelPow μ (airyHankelShift s) a x z *
          (kernelPow μ (airyHankelShift s) b z w * airyHankelShift s w y)) =
          fun z ↦ (kernelPow μ (airyHankelShift s) a x z *
            kernelPow μ (airyHankelShift s) b z w) * airyHankelShift s w y := funext fun _ ↦ by ring
      rw [h', integral_mul_const, ← kernelMul_def, ihb a x w]
    simp_rw [hst]; rw [← kernelMul_def, ← kernelPow_succ]
    rw [show a + b + 1 + 1 = a + (b + 1) + 1 by omega]

/-- Continuity and exponential decay bound for `airyEvenResolvent`. -/
theorem airyEvenResolvent_bound_and_cont {C s : ℝ} (hC : 0 < C)
    (hbd : ∀ t : ℝ, |Real.airyAi t| ≤ C * Real.exp (-t)) (hr : C * Real.exp (-s) ≤ 1 / 2) :
    Continuous (Function.uncurry (airyEvenResolvent s)) ∧
      ∀ x y : ℝ, |airyEvenResolvent s x y| ≤
        2 * (C * Real.exp (-s)) ^ 2 * Real.exp (-x) * Real.exp (-y) := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let r : ℝ := C * Real.exp (-s)
  have hr2 : r ^ 2 ≤ 1 / 4 := by nlinarith [show 0 ≤ r by positivity]
  have hterm_bd : ∀ (m : ℕ) (x y : ℝ), |kernelPow μ (airyHankelShift s) (2 * m + 1) x y| ≤
      (r ^ 2 * (1 / 4 : ℝ) ^ m) * (Real.exp (-x) * Real.exp (-y)) := fun m x y ↦ by
    refine (kernelPow_airyHankel_bound (s := s) hC hbd (2 * m + 1)).2 x y |>.trans ?_
    have hp : r ^ (2 * m + 2) ≤ r ^ 2 * (1 / 4 : ℝ) ^ m := by
      rw [pow_add, pow_mul, mul_comm ((r ^ 2) ^ m)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr2 m) (by positivity)
    calc r ^ (2 * m + 2) * Real.exp (-x) * Real.exp (-y)
        = r ^ (2 * m + 2) * (Real.exp (-x) * Real.exp (-y)) := by ring
      _ ≤ (r ^ 2 * (1 / 4 : ℝ) ^ m) * (Real.exp (-x) * Real.exp (-y)) := by gcongr
  have hgeom : Summable fun m : ℕ ↦ r ^ 2 * (1 / 4 : ℝ) ^ m :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have htsum_geom : ∑' m : ℕ, r ^ 2 * (1 / 4 : ℝ) ^ m = (4 / 3 : ℝ) * r ^ 2 := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
  refine ⟨continuous_iff_continuousAt.mpr fun p ↦ ?_, fun x y ↦ ?_⟩
  · have hfun : Function.uncurry (airyEvenResolvent s) = fun q : ℝ × ℝ ↦
        -∑' m : ℕ, kernelPow μ (airyHankelShift s) (2 * m + 1) q.1 q.2 :=
      funext fun ⟨_, _⟩ ↦ airyEvenResolvent_def s _ _
    rw [hfun]
    have hcont_on : ContinuousOn (fun q : ℝ × ℝ ↦
        ∑' m : ℕ, kernelPow μ (airyHankelShift s) (2 * m + 1) q.1 q.2) (Metric.ball p 1) := by
      refine (tendstoUniformlyOn_tsum_nat (u := fun m ↦
          (r ^ 2 * (1 / 4 : ℝ) ^ m) * (Real.exp (-(p.1 - 1)) * Real.exp (-(p.2 - 1))))
        (hgeom.mul_right _) (fun m q hq ↦ ?_)).continuousOn ((Eventually.of_forall fun n ↦ by
          induction n with
          | zero => simpa using (continuousOn_const : ContinuousOn (fun _ : ℝ × ℝ ↦ (0 : ℝ)) _)
          | succ n ih =>
            have hct : ContinuousOn
                (fun x : ℝ × ℝ ↦ kernelPow μ (airyHankelShift s) (2 * n + 1) x.1 x.2)
                (Metric.ball p 1) :=
              (kernelPow_airyHankel_bound (s := s) hC hbd (2 * n + 1)).1.continuousOn
            exact (ih.add hct).congr fun x _ ↦ Finset.sum_range_succ _ _).frequently)
      obtain ⟨hq1, hq2⟩ := prod_ball_coords hq
      rw [Real.norm_eq_abs]
      have he1 : Real.exp (-q.1) ≤ Real.exp (-(p.1 - 1)) := Real.exp_le_exp.mpr (by linarith)
      have he2 : Real.exp (-q.2) ≤ Real.exp (-(p.2 - 1)) := Real.exp_le_exp.mpr (by linarith)
      exact (hterm_bd m q.1 q.2).trans (by gcongr)
    exact (hcont_on.continuousAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))).neg
  · rw [airyEvenResolvent_def, abs_neg]
    have hsm0 : Summable fun m : ℕ ↦ kernelPow μ (airyHankelShift s) (2 * m + 1) x y :=
      (hgeom.mul_right (Real.exp (-x) * Real.exp (-y))).of_norm_bounded fun m ↦ by
        rw [Real.norm_eq_abs]; exact hterm_bd m x y
    have hsm : Summable fun m : ℕ ↦ ‖kernelPow μ (airyHankelShift s) (2 * m + 1) x y‖ := hsm0.norm
    have hnorm := norm_tsum_le_tsum_norm hsm
    have hle : ∑' m : ℕ, ‖kernelPow μ (airyHankelShift s) (2 * m + 1) x y‖ ≤
        ∑' m : ℕ, (r ^ 2 * (1 / 4 : ℝ) ^ m) * (Real.exp (-x) * Real.exp (-y)) :=
      hsm.tsum_le_tsum (fun m ↦ by rw [Real.norm_eq_abs]; exact hterm_bd m x y) (hgeom.mul_right _)
    rw [tsum_mul_right, htsum_geom] at hle
    have h1 : |∑' m, kernelPow μ (airyHankelShift s) (2 * m + 1) x y| ≤
        (4 / 3 : ℝ) * r ^ 2 * (Real.exp (-x) * Real.exp (-y)) := by
      rw [← Real.norm_eq_abs]; exact hnorm.trans hle
    have hnn : 0 ≤ r ^ 2 * Real.exp (-x) * Real.exp (-y) := by positivity
    linarith

/-- Action of `airyEvenResolvent` on powers `B_s^{j + 1}`. -/
theorem integral_airyEvenResolvent_mul_pow {C s : ℝ} (hC : 0 < C)
    (hbd : ∀ t : ℝ, |Real.airyAi t| ≤ C * Real.exp (-t)) (hr : C * Real.exp (-s) ≤ 1 / 2)
    (j : ℕ) (x y : ℝ) :
    ∫ z in Ioi (0 : ℝ), airyEvenResolvent s x z *
        kernelPow (volume.restrict (Ioi (0 : ℝ))) (airyHankelShift s) j z y =
      -∑' m : ℕ, kernelPow (volume.restrict (Ioi (0 : ℝ))) (airyHankelShift s)
        (2 * m + 2 + j) x y := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let r : ℝ := C * Real.exp (-s)
  have hr2 : r ^ 2 ≤ 1 / 4 := by nlinarith [show 0 ≤ r by positivity]
  have hj_bd := (kernelPow_airyHankel_bound (s := s) hC hbd j).2
  have hj_ct := (kernelPow_airyHankel_bound (s := s) hC hbd j).1
  simp_rw [airyEvenResolvent_def, neg_mul, integral_neg]; congr 1
  have hsum_in : (fun z : ℝ ↦ (∑' m : ℕ, kernelPow μ (airyHankelShift s) (2 * m + 1) x z) *
      kernelPow μ (airyHankelShift s) j z y) = fun z ↦
      ∑' m : ℕ, kernelPow μ (airyHankelShift s) (2 * m + 1) x z *
        kernelPow μ (airyHankelShift s) j z y := funext fun _ ↦ tsum_mul_right.symm
  rw [hsum_in]
  have hint_m : ∀ m : ℕ, Integrable (fun z : ℝ ↦
      kernelPow μ (airyHankelShift s) (2 * m + 1) x z *
        kernelPow μ (airyHankelShift s) j z y) μ := fun m ↦
    integrableOn_Ioi_exp_bd (by norm_num : (0 : ℝ) < 2)
      (((kernelPow_airyHankel_bound (s := s) hC hbd (2 * m + 1)).1.comp
        (continuous_const.prodMk continuous_id)).mul
        (hj_ct.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable
      (C := r ^ (2 * m + 3 + j) * Real.exp (-x) * Real.exp (-y)) fun z _ ↦ by
        rw [abs_mul]
        have ex : Real.exp (-z) * Real.exp (-z) = Real.exp (-2 * z) := by
          rw [← Real.exp_add]; congr 1; ring
        calc _ ≤ (r ^ (2 * m + 2) * Real.exp (-x) * Real.exp (-z)) *
              (r ^ (j + 1) * Real.exp (-z) * Real.exp (-y)) :=
              mul_le_mul ((kernelPow_airyHankel_bound (s := s) hC hbd (2 * m + 1)).2 x z)
                (hj_bd z y) (abs_nonneg _) (by positivity)
          _ = r ^ (2 * m + 3 + j) * Real.exp (-x) * Real.exp (-y) *
              (Real.exp (-z) * Real.exp (-z)) := by
              rw [show 2 * m + 3 + j = (2 * m + 2) + (j + 1) by omega, pow_add]; ring
          _ = _ := by rw [ex]
  have hnorm_m : ∀ m : ℕ, ∫ z in Ioi (0 : ℝ),
      ‖kernelPow μ (airyHankelShift s) (2 * m + 1) x z * kernelPow μ (airyHankelShift s) j z y‖ ≤
      (r ^ (j + 3) * Real.exp (-x) * Real.exp (-y)) * (1 / 4 : ℝ) ^ m := fun m ↦ by
    have h1 : ∫ z in Ioi (0 : ℝ),
        |kernelPow μ (airyHankelShift s) (2 * m + 1) x z * kernelPow μ (airyHankelShift s) j z y| ≤
        ∫ z in Ioi (0 : ℝ), (r ^ (2 * m + 3 + j) * Real.exp (-x) * Real.exp (-y)) *
          Real.exp (-2 * z) :=
      setIntegral_mono_on (hint_m m).abs
        ((integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0).const_mul _) measurableSet_Ioi
        fun z _ ↦ by
          rw [abs_mul]
          have ex : Real.exp (-z) * Real.exp (-z) = Real.exp (-2 * z) := by
            rw [← Real.exp_add]; congr 1; ring
          calc _ ≤ (r ^ (2 * m + 2) * Real.exp (-x) * Real.exp (-z)) *
                (r ^ (j + 1) * Real.exp (-z) * Real.exp (-y)) :=
                mul_le_mul ((kernelPow_airyHankel_bound (s := s) hC hbd (2 * m + 1)).2 x z)
                  (hj_bd z y) (abs_nonneg _) (by positivity)
            _ = r ^ (2 * m + 3 + j) * Real.exp (-x) * Real.exp (-y) *
                (Real.exp (-z) * Real.exp (-z)) := by
                rw [show 2 * m + 3 + j = (2 * m + 2) + (j + 1) by omega, pow_add]; ring
            _ = _ := by rw [ex]
    rw [integral_const_mul, integral_Ioi_exp_neg' (by norm_num : (0 : ℝ) < 2) 0,
      mul_zero, Real.exp_zero] at h1
    have hp : r ^ (2 * m + 3 + j) ≤ r ^ (j + 3) * (1 / 4 : ℝ) ^ m := by
      rw [show 2 * m + 3 + j = (j + 3) + 2 * m by omega, pow_add, pow_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr2 m) (by positivity)
    have hnn : 0 ≤ r ^ (j + 3) * Real.exp (-x) * Real.exp (-y) * (1 / 4 : ℝ) ^ m := by positivity
    have hle : r ^ (2 * m + 3 + j) * Real.exp (-x) * Real.exp (-y) ≤
        r ^ (j + 3) * Real.exp (-x) * Real.exp (-y) * (1 / 4 : ℝ) ^ m := by
      calc _ ≤ (r ^ (j + 3) * (1 / 4 : ℝ) ^ m) * Real.exp (-x) * Real.exp (-y) := by gcongr
        _ = _ := by ring
    have h2 : r ^ (2 * m + 3 + j) * Real.exp (-x) * Real.exp (-y) * (1 / 2) ≤
        r ^ (j + 3) * Real.exp (-x) * Real.exp (-y) * (1 / 4 : ℝ) ^ m := by linarith
    have h1' : ∫ z in Ioi (0 : ℝ), ‖kernelPow μ (airyHankelShift s) (2 * m + 1) x z *
        kernelPow μ (airyHankelShift s) j z y‖ ≤
        r ^ (2 * m + 3 + j) * Real.exp (-x) * Real.exp (-y) * (1 / 2) := by
      simpa [Real.norm_eq_abs] using h1
    exact h1'.trans h2
  rw [← integral_tsum_of_summable_integral_norm hint_m
    (((summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left _
      ).of_nonneg_of_le (fun m ↦ integral_nonneg fun _ ↦ norm_nonneg _) hnorm_m)]
  congr 1; funext m
  simpa [kernelMul_def, show 2 * m + 1 + j + 1 = 2 * m + 2 + j by omega] using
    kernelMul_kernelPow_airyHankel s (2 * m + 1) j x y

/-- Resolvent identity `(I - R₂)(I - B_s²) = I`, i.e., `kernelCompSub R₂ B_s² = 0`. -/
theorem kernelCompSub_airyEvenResolvent_K {C s : ℝ} (hC : 0 < C)
    (hbd : ∀ t : ℝ, |Real.airyAi t| ≤ C * Real.exp (-t)) (hr : C * Real.exp (-s) ≤ 1 / 2)
    (x y : ℝ) :
    kernelCompSub (volume.restrict (Ioi (0 : ℝ))) (airyEvenResolvent s)
      (kernelPow (volume.restrict (Ioi (0 : ℝ))) (airyHankelShift s) 1) x y = 0 := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let r : ℝ := C * Real.exp (-s)
  have hr2 : r ^ 2 ≤ 1 / 4 := by nlinarith [show 0 ≤ r by positivity]
  have hsum : Summable fun m : ℕ ↦ kernelPow μ (airyHankelShift s) (2 * m + 1) x y :=
    (((summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left
      (r ^ 2)).mul_right (Real.exp (-x) * Real.exp (-y))).of_norm_bounded fun m ↦ by
        rw [Real.norm_eq_abs]
        refine (kernelPow_airyHankel_bound (s := s) hC hbd (2 * m + 1)).2 x y |>.trans ?_
        have hp : r ^ (2 * m + 2) ≤ r ^ 2 * (1 / 4 : ℝ) ^ m := by
          rw [pow_add, pow_mul, mul_comm ((r ^ 2) ^ m)]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr2 m) (by positivity)
        calc r ^ (2 * m + 2) * Real.exp (-x) * Real.exp (-y)
            = r ^ (2 * m + 2) * (Real.exp (-x) * Real.exp (-y)) := by ring
          _ ≤ (r ^ 2 * (1 / 4 : ℝ) ^ m) * (Real.exp (-x) * Real.exp (-y)) := by gcongr
  rw [kernelCompSub_def, kernelMul_def, integral_airyEvenResolvent_mul_pow hC hbd hr 1 x y,
    airyEvenResolvent_def, hsum.tsum_eq_zero_add]
  simp only [mul_zero, zero_add, show ∀ m, 2 * (m + 1) + 1 = 2 * m + 2 + 1 by intro m; omega]
  ring

/-- Joint continuity of the three GOE Airy kernel components `goeAiryS`, `goeAiryD`, and
`goeAiryISmooth`. -/
theorem continuous_goeAiry_components :
    Continuous (Function.uncurry goeAiryS) ∧
    Continuous (Function.uncurry goeAiryD) ∧
    Continuous (Function.uncurry goeAiryISmooth) := by
  obtain ⟨C₁, hC₁, h1⟩ := abs_airyAi_le_exp_mul (σ := 1) zero_lt_one
  obtain ⟨C₂, hC₂, h2⟩ := abs_deriv_airyAi_le_exp_mul (σ := 1) zero_lt_one
  let C : ℝ := max C₁ C₂
  have hC : 0 < C := lt_of_lt_of_le hC₁ (le_max_left _ _)
  have hf1 : ∀ t, |Real.airyAi t| ≤ C * Real.exp (-t) := fun t ↦ by
    have h := h1 t; rw [neg_one_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have hf2 : ∀ t, |deriv Real.airyAi t| ≤ C * Real.exp (-t) := fun t ↦ by
    have h := h2 t; rw [neg_one_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  have hcont_psi : Continuous fun a : ℝ ↦ ∫ u in Ioi a, Real.airyAi u :=
    continuous_iff_continuousAt.mpr fun a ↦ (hasDerivAt_airyPsi a).continuousAt
  have hpsi_bd : ∀ a : ℝ, |∫ u in Ioi a, Real.airyAi u| ≤ C * Real.exp (-a) := fun a ↦ by
    have h := abs_integral_Ioi_exp_bd zero_lt_one
      (Real.continuous_airyAi.comp (continuous_id.add continuous_const)).aestronglyMeasurable
      (C := C * Real.exp (-a)) fun w _ ↦ (hf1 (w + a)).trans_eq (by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring)
    have hsh : ∫ w in Ioi (0 : ℝ), Real.airyAi (w + a) = ∫ u in Ioi a, Real.airyAi u := by
      have hm := (measurePreserving_add_right (volume : Measure ℝ) a).setIntegral_preimage_emb
        (measurableEmbedding_addRight a) Real.airyAi (Ioi a)
      have hp : (fun w : ℝ ↦ w + a) ⁻¹' Ioi a = Ioi (0 : ℝ) := by ext w; simp
      rw [hp] at hm; exact hm
    simpa [hsh] using h
  have hprod_bd : ∀ (f g : ℝ → ℝ), (∀ t, |f t| ≤ C * Real.exp (-t)) →
      (∀ t, |g t| ≤ C * Real.exp (-t)) → ∀ x y w : ℝ,
      |f (x + w) * g (y + w)| ≤ C ^ 2 * Real.exp (-x - y) * Real.exp (-2 * w) :=
    fun f g hf hg x y w ↦ by
      rw [abs_mul]
      have hex : Real.exp (-(x + w)) * Real.exp (-(y + w)) =
          Real.exp (-x - y) * Real.exp (-2 * w) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      calc _ ≤ (C * Real.exp (-(x + w))) * (C * Real.exp (-(y + w))) :=
            mul_le_mul (hf _) (hg _) (abs_nonneg _) (by positivity)
        _ = _ := by linear_combination C ^ 2 * hex
  have hK_cont : Continuous fun p : ℝ × ℝ ↦ (airyKernel (p.1 : ℂ) (p.2 : ℂ)).re :=
    continuous_iff_continuousAt.mpr fun p ↦ by
      have hfun : (fun q : ℝ × ℝ ↦ (airyKernel (q.1 : ℂ) (q.2 : ℂ)).re) = fun q ↦
          ∫ w in Ioi (0 : ℝ), Real.airyAi (q.1 + w) * Real.airyAi (q.2 + w) :=
        funext fun q ↦ tw_re_aiKer_eq_int_Ioi₁ q.1 q.2
      rw [hfun]
      exact continuousAt_of_dominated
        (bound := fun w ↦ C ^ 2 * Real.exp (-(p.1 - 1) - (p.2 - 1)) * Real.exp (-2 * w))
        (Eventually.of_forall fun q ↦
          ((Real.continuous_airyAi.comp (continuous_const.add continuous_id)).mul
            (Real.continuous_airyAi.comp
              (continuous_const.add continuous_id))).aestronglyMeasurable)
        (Filter.eventually_of_mem (Metric.ball_mem_nhds p zero_lt_one) fun q hq ↦
          Eventually.of_forall fun w ↦ by
            obtain ⟨hq1, hq2⟩ := prod_ball_coords hq
            rw [Real.norm_eq_abs]
            have he : Real.exp (-q.1 - q.2) ≤ Real.exp (-(p.1 - 1) - (p.2 - 1)) :=
              Real.exp_le_exp.mpr (by linarith)
            exact (hprod_bd _ _ hf1 hf1 q.1 q.2 w).trans (by gcongr))
        ((integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0).const_mul _)
        (Eventually.of_forall fun w ↦
          ((Real.continuous_airyAi.comp (continuous_fst.add continuous_const)).mul
            (Real.continuous_airyAi.comp (continuous_snd.add continuous_const))).continuousAt)
  refine ⟨?_, ?_, ?_⟩
  · have hfun : Function.uncurry goeAiryS = fun p : ℝ × ℝ ↦
        (airyKernel (p.1 : ℂ) (p.2 : ℂ)).re +
          (1 / 2 : ℝ) * Real.airyAi p.1 * (1 - ∫ u in Ioi p.2, Real.airyAi u) :=
      funext fun ⟨x, y⟩ ↦ goeAiryS_def x y
    rw [hfun]
    exact hK_cont.add ((continuous_const.mul (Real.continuous_airyAi.comp continuous_fst)).mul
      (continuous_const.sub (hcont_psi.comp continuous_snd)))
  · exact continuous_iff_continuousAt.mpr fun p ↦ by
      have hfun : Function.uncurry goeAiryD = fun q : ℝ × ℝ ↦ (1 / 2 : ℝ) *
          ∫ w in Ioi (0 : ℝ), (deriv Real.airyAi (q.1 + w) * Real.airyAi (q.2 + w) -
            Real.airyAi (q.1 + w) * deriv Real.airyAi (q.2 + w)) :=
        funext fun ⟨x, y⟩ ↦ goeAiryD_def x y
      rw [hfun]
      exact ContinuousAt.const_mul (continuousAt_of_dominated
        (bound := fun w ↦ 2 * C ^ 2 * Real.exp (-(p.1 - 1) - (p.2 - 1)) * Real.exp (-2 * w))
        (Eventually.of_forall fun q ↦
          (((continuous_deriv_airyAi_real'.comp (continuous_const.add continuous_id)).mul
            (Real.continuous_airyAi.comp (continuous_const.add continuous_id))).sub
          ((Real.continuous_airyAi.comp (continuous_const.add continuous_id)).mul
            (continuous_deriv_airyAi_real'.comp (continuous_const.add continuous_id)))
            ).aestronglyMeasurable)
        (Filter.eventually_of_mem (Metric.ball_mem_nhds p zero_lt_one) fun q hq ↦
          Eventually.of_forall fun w ↦ by
            obtain ⟨hq1, hq2⟩ := prod_ball_coords hq
            rw [Real.norm_eq_abs]
            have he : Real.exp (-q.1 - q.2) ≤ Real.exp (-(p.1 - 1) - (p.2 - 1)) :=
              Real.exp_le_exp.mpr (by linarith)
            exact (abs_sub _ _).trans (by
              dsimp only [Function.comp_def, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, id_eq]
              have a := hprod_bd _ _ hf2 hf1 q.1 q.2 w
              have b := hprod_bd _ _ hf1 hf2 q.1 q.2 w
              calc _ ≤ 2 * C ^ 2 * Real.exp (-q.1 - q.2) * Real.exp (-2 * w) := by linarith
                _ ≤ _ := by gcongr))
        ((integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0).const_mul _)
        (Eventually.of_forall fun w ↦
          (((continuous_deriv_airyAi_real'.comp (continuous_fst.add continuous_const)).mul
            (Real.continuous_airyAi.comp (continuous_snd.add continuous_const))).sub
          ((Real.continuous_airyAi.comp (continuous_fst.add continuous_const)).mul
            (continuous_deriv_airyAi_real'.comp (continuous_snd.add continuous_const)))
            ).continuousAt)) _
  · exact continuous_iff_continuousAt.mpr fun p ↦ by
      have hfun : Function.uncurry goeAiryISmooth = fun q : ℝ × ℝ ↦ -(1 / 2 : ℝ) *
          ∫ w in Ioi (0 : ℝ),
            (Real.airyAi (q.1 + w) * (1 - ∫ u in Ioi (q.2 + w), Real.airyAi u) -
              Real.airyAi (q.2 + w) * (1 - ∫ u in Ioi (q.1 + w), Real.airyAi u)) :=
        funext fun ⟨x, y⟩ ↦ goeAiryISmooth_def x y
      rw [hfun]
      let M : ℝ := C * (1 + C * Real.exp (-(p.2 - 1))) * Real.exp (-(p.1 - 1)) +
        C * (1 + C * Real.exp (-(p.1 - 1))) * Real.exp (-(p.2 - 1))
      exact ContinuousAt.const_mul (continuousAt_of_dominated
        (bound := fun w ↦ M * Real.exp (-1 * w))
        (Eventually.of_forall fun q ↦
          (((Real.continuous_airyAi.comp (continuous_const.add continuous_id)).mul
            (continuous_const.sub (hcont_psi.comp (continuous_const.add continuous_id)))).sub
          ((Real.continuous_airyAi.comp (continuous_const.add continuous_id)).mul
            (continuous_const.sub (hcont_psi.comp (continuous_const.add continuous_id))))
            ).aestronglyMeasurable)
        (Filter.eventually_of_mem (Metric.ball_mem_nhds p zero_lt_one) fun q hq ↦
          (ae_restrict_mem measurableSet_Ioi).mono fun w hw ↦ by
            obtain ⟨hq1, hq2⟩ := prod_ball_coords hq
            rw [Real.norm_eq_abs, neg_one_mul]
            have hb : ∀ a b a0 b0 : ℝ, a0 ≤ a → b0 ≤ b →
                |Real.airyAi (a + w) * (1 - ∫ u in Ioi (b + w), Real.airyAi u)| ≤
                  C * (1 + C * Real.exp (-b0)) * Real.exp (-a0) * Real.exp (-w) :=
              fun a b a0 b0 ha hb ↦ by
                rw [abs_mul]
                have hA : |Real.airyAi (a + w)| ≤ C * Real.exp (-a0) * Real.exp (-w) := by
                  have h1 : |Real.airyAi (a + w)| ≤ C * Real.exp (-a) * Real.exp (-w) :=
                    (hf1 (a + w)).trans_eq (by rw [mul_assoc, ← Real.exp_add]; congr 2; ring)
                  have he : Real.exp (-a) ≤ Real.exp (-a0) := Real.exp_le_exp.mpr (by linarith)
                  exact h1.trans (by gcongr)
                have hP : |1 - ∫ u in Ioi (b + w), Real.airyAi u| ≤ 1 + C * Real.exp (-b0) :=
                  (abs_sub _ _).trans (by
                    rw [abs_one]
                    have he : Real.exp (-(b + w)) ≤ Real.exp (-b0) :=
                      Real.exp_le_exp.mpr (by linarith [hw.out])
                    nlinarith [hpsi_bd (b + w)])
                calc _ ≤ (C * Real.exp (-a0) * Real.exp (-w)) * (1 + C * Real.exp (-b0)) :=
                      mul_le_mul hA hP (abs_nonneg _) (by positivity)
                  _ = _ := by ring
            exact (abs_sub _ _).trans (by
              dsimp only [Function.comp_def, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, id_eq]
              have t1 := hb q.1 q.2 (p.1 - 1) (p.2 - 1) hq1 hq2
              have t2 := hb q.2 q.1 (p.2 - 1) (p.1 - 1) hq2 hq1
              dsimp only [M]; linarith))
        ((integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0).const_mul M)
        (Eventually.of_forall fun w ↦
          (((Real.continuous_airyAi.comp (continuous_fst.add continuous_const)).mul
            (continuous_const.sub (hcont_psi.comp (continuous_snd.add continuous_const)))).sub
          ((Real.continuous_airyAi.comp (continuous_snd.add continuous_const)).mul
            (continuous_const.sub (hcont_psi.comp (continuous_fst.add continuous_const))))
            ).continuousAt)) _

end ProbabilityTheory

end
