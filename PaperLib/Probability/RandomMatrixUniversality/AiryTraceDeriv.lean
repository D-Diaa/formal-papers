module

public import PaperLib.Probability.RandomMatrixUniversality.AiryResolventCalculus
public import PaperLib.Probability.RandomMatrixUniversality.FredholmTraceIdentity

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Iterated Airy Hankel Kernels and Exact Trace Derivatives

This module establishes the kernel-iteration and trace-differentiation identities for the
shifted Airy Hankel kernel `airyHankelKernelFun s` and the shifted Airy kernel
`airyShiftedKernelFun s`:

1. Odd Hankel kernel iterates coincide with iterates of the shifted Airy kernel on `[0, ∞)^2`:
   `iterKernel B_s (2m + 1) (x, y) = iterKernel K_s m (x, y)` and
   `kernelTracePow K_s m = kernelTracePow B_s (2m + 1)`.
2. At the origin `(0, 0)`, iterated Hankel kernels are Airy inner products:
   `iterKernel B_s 0 (0, 0) = Real.airyAi s`,
   `iterKernel B_s (n + 1) (0, 0) = ⟪airyVec s, (airyHankelOp s) ^ n (airyVec s)⟫_ℝ`,
   giving both odd (`⟪a_s, K_s^m a_s⟫`) and even (`⟪b_s, K_s^m a_s⟫`) origin identities.
3. Telescoping domain shifts yield the exact trace derivative
   `d/ds kernelTracePow B_s n = -((n + 1) / 2) * iterKernel B_s n (0, 0)`,
   and consequently `d/ds kernelTracePow K_s m = -(m + 1) * ⟪a_s, K_s^m a_s⟫`.
-/

public section
noncomputable section

open MeasureTheory Filter Topology Real InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace

namespace ProbabilityTheory

private lemma integrableOn_exp_neg_mul_Ioi_zero {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ ↦ Real.exp (-a * x)) airyPosMeasure :=
  integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0

private lemma measurePreserving_add_right_Ioi (a : ℝ) :
    MeasurePreserving (fun u : ℝ ↦ u + a) airyPosMeasure (volume.restrict (Set.Ioi a)) := by
  have hmp : MeasurePreserving (fun u : ℝ ↦ u + a) (volume : Measure ℝ) volume :=
    measurePreserving_add_right volume a
  have hpre : (fun u : ℝ ↦ u + a) ⁻¹' Set.Ioi a = Set.Ioi (0 : ℝ) := by
    ext u; simp [Set.mem_Ioi]
  have h := hmp.restrict_preimage_emb (MeasurableEquiv.addRight a).measurableEmbedding (Set.Ioi a)
  simpa only [hpre] using h

private lemma integral_Ioi_add_right_eq (f : ℝ → ℝ) (a : ℝ) :
    ∫ x in Set.Ioi (0 : ℝ), f (x + a) = ∫ u in Set.Ioi a, f u :=
  (measurePreserving_add_right_Ioi a).integral_comp
    (MeasurableEquiv.addRight a).measurableEmbedding f

private lemma continuous_airyHankelKernelFun (s : ℝ) : Continuous (airyHankelKernelFun s) := by
  have h : airyHankelKernelFun s = fun p : ℝ × ℝ ↦ Real.airyAi (p.1 + p.2 + s) := rfl
  rw [h]
  exact Real.contDiff_airyAi.continuous.comp
    ((continuous_fst.add continuous_snd).add continuous_const)

private lemma exists_abs_airyHankelKernelFun_le (s : ℝ) :
    ∃ M ≥ 0, ∀ x, 0 ≤ x → ∀ y, 0 ≤ y →
      |airyHankelKernelFun s (x, y)| ≤ M * Real.exp (-1 * (x + y)) := by
  obtain ⟨C, hC, hAi⟩ := exists_abs_real_airyAi_le_exp zero_lt_one
  refine ⟨C * Real.exp (-s), by positivity, fun x _ y _ ↦ ?_⟩
  rw [airyHankelKernelFun_def]
  calc |Real.airyAi (x + y + s)|
      ≤ C * Real.exp (-1 * (x + y + s)) := hAi (x + y + s)
    _ = C * Real.exp (-s) * Real.exp (-1 * (x + y)) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-! ### Iterated Hankel kernels and origin inner-product identities -/

/-- Odd Hankel iterates coincide with iterates of the shifted Airy kernel on `[0, ∞)^2`:
`iterKernel B_s (2m + 1) (x, y) = iterKernel K_s m (x, y)`. -/
theorem iterKernel_airyHankel_odd (s : ℝ) (m : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    iterKernel (airyHankelKernelFun s) (2 * m + 1) (x, y) =
      iterKernel (airyShiftedKernelFun s) m (x, y) := by
  obtain ⟨M, hM, hbound⟩ := exists_abs_airyHankelKernelFun_le s
  have hbase : ∀ a b : ℝ, iterKernel (airyHankelKernelFun s) 1 (a, b) =
      airyShiftedKernelFun s (a, b) := fun a b ↦ by
    rw [iterKernel_succ, iterKernel_zero, airyShiftedKernelFun_def, re_airyKernel_eq_integral_Ioi]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only
    rw [airyHankelKernelFun_def, airyHankelKernelFun_def]
    congr 1 <;> congr 1 <;> ring
  induction m generalizing x y with
  | zero =>
    simpa [iterKernel_zero] using hbase x y
  | succ m ih =>
    have hstep : 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 := by ring
    rw [hstep, iterKernel_succ]
    simp_rw [iterKernel_succ]
    obtain ⟨hbd, hcn⟩ := abs_iterKernel_le (continuous_airyHankelKernelFun s) hM zero_lt_one
      hbound (2 * m + 1)
    have hprod_int : Integrable (fun p : ℝ × ℝ ↦
        iterKernel (airyHankelKernelFun s) (2 * m + 1) (x, p.2) *
          airyHankelKernelFun s (p.2, p.1) * airyHankelKernelFun s (p.1, y))
        (airyPosMeasure.prod airyPosMeasure) := by
      have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
          iterKernel (airyHankelKernelFun s) (2 * m + 1) (x, p.2) *
            airyHankelKernelFun s (p.2, p.1) * airyHankelKernelFun s (p.1, y))
          (airyPosMeasure.prod airyPosMeasure) := by
        have h1 : ContinuousOn (fun p : ℝ × ℝ ↦
            iterKernel (airyHankelKernelFun s) (2 * m + 1) (x, p.2))
            (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
          hcn.comp (continuousOn_const.prodMk continuousOn_snd) fun p hp ↦
            ⟨hx, (Set.mem_Ioi.mp hp.2).le⟩
        have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ airyHankelKernelFun s (p.2, p.1))
            (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
          ((continuous_airyHankelKernelFun s).comp
            (continuous_snd.prodMk continuous_fst)).continuousOn
        have h3 : ContinuousOn (fun p : ℝ × ℝ ↦ airyHankelKernelFun s (p.1, y))
            (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
          ((continuous_airyHankelKernelFun s).comp
            (continuous_fst.prodMk continuous_const)).continuousOn
        have hprod_res : airyPosMeasure.prod airyPosMeasure =
            (volume.prod volume).restrict (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
          Measure.prod_restrict (Set.Ioi (0 : ℝ)) (Set.Ioi (0 : ℝ))
        rw [hprod_res]
        exact ((h1.mul h2).mul h3).aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioi)
      have hdom : Integrable (fun p : ℝ × ℝ ↦
          (M * (M / (2 * 1)) ^ (2 * m + 1) * M * M * Real.exp (-1 * (x + y))) *
            (Real.exp (-(2 : ℝ) * p.1) * Real.exp (-(2 : ℝ) * p.2)))
          (airyPosMeasure.prod airyPosMeasure) :=
        ((integrableOn_exp_neg_mul_Ioi_zero (by norm_num : (0 : ℝ) < 2)).mul_prod
          (integrableOn_exp_neg_mul_Ioi_zero (by norm_num : (0 : ℝ) < 2))).const_mul _
      refine hdom.mono' hmeas ?_
      have hprod_ae : ∀ᵐ p : ℝ × ℝ ∂(airyPosMeasure.prod airyPosMeasure), 0 < p.1 ∧ 0 < p.2 :=
        (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)).and
          (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi))
      filter_upwards [hprod_ae] with p ⟨hp1, hp2⟩
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      calc |iterKernel (airyHankelKernelFun s) (2 * m + 1) (x, p.2)| *
              |airyHankelKernelFun s (p.2, p.1)| * |airyHankelKernelFun s (p.1, y)|
          ≤ (M * (M / (2 * 1)) ^ (2 * m + 1) * Real.exp (-1 * (x + p.2))) *
              (M * Real.exp (-1 * (p.2 + p.1))) * (M * Real.exp (-1 * (p.1 + y))) :=
            mul_le_mul (mul_le_mul (hbd x hx p.2 hp2.le) (hbound p.2 hp2.le p.1 hp1.le)
              (abs_nonneg _) (by positivity))
              (hbound p.1 hp1.le y hy) (abs_nonneg _) (by positivity)
        _ = (M * (M / (2 * 1)) ^ (2 * m + 1) * M * M * Real.exp (-1 * (x + y))) *
              (Real.exp (-(2 : ℝ) * p.1) * Real.exp (-(2 : ℝ) * p.2)) := by
            have hexp : Real.exp (-1 * (x + p.2)) * Real.exp (-1 * (p.2 + p.1)) *
                Real.exp (-1 * (p.1 + y)) =
                Real.exp (-1 * (x + y)) * (Real.exp (-(2 : ℝ) * p.1) *
                  Real.exp (-(2 : ℝ) * p.2)) := by
              rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
              congr 1; ring
            calc (M * (M / (2 * 1)) ^ (2 * m + 1) * Real.exp (-1 * (x + p.2))) *
                  (M * Real.exp (-1 * (p.2 + p.1))) * (M * Real.exp (-1 * (p.1 + y)))
                = (M * (M / (2 * 1)) ^ (2 * m + 1) * M * M) *
                    (Real.exp (-1 * (x + p.2)) * Real.exp (-1 * (p.2 + p.1)) *
                      Real.exp (-1 * (p.1 + y))) := by ring
              _ = _ := by rw [hexp]; ring
    calc ∫ v in Set.Ioi (0 : ℝ),
          (∫ u in Set.Ioi (0 : ℝ),
            iterKernel (airyHankelKernelFun s) (2 * m + 1) (x, u) *
              airyHankelKernelFun s (u, v)) * airyHankelKernelFun s (v, y)
        = ∫ v in Set.Ioi (0 : ℝ), ∫ u in Set.Ioi (0 : ℝ),
            iterKernel (airyHankelKernelFun s) (2 * m + 1) (x, u) *
              airyHankelKernelFun s (u, v) * airyHankelKernelFun s (v, y) := by
          refine integral_congr_ae (.of_forall fun v ↦ ?_)
          exact (integral_mul_const _ _).symm
      _ = ∫ u in Set.Ioi (0 : ℝ), ∫ v in Set.Ioi (0 : ℝ),
            iterKernel (airyHankelKernelFun s) (2 * m + 1) (x, u) *
              airyHankelKernelFun s (u, v) * airyHankelKernelFun s (v, y) :=
          integral_integral_swap hprod_int
      _ = ∫ u in Set.Ioi (0 : ℝ),
            iterKernel (airyHankelKernelFun s) (2 * m + 1) (x, u) *
              iterKernel (airyHankelKernelFun s) 1 (u, y) := by
          refine integral_congr_ae (.of_forall fun u ↦ ?_)
          simp_rw [mul_assoc, integral_const_mul, iterKernel_succ, iterKernel_zero]
      _ = ∫ u in Set.Ioi (0 : ℝ),
            iterKernel (airyShiftedKernelFun s) m (x, u) * airyShiftedKernelFun s (u, y) := by
          refine integral_congr_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          rw [ih hx (Set.mem_Ioi.mp hu).le, hbase u y]

/-- Trace powers of `K_s` equal odd trace powers of `B_s`:
`kernelTracePow K_s m = kernelTracePow B_s (2 * m + 1)`. -/
theorem kernelTracePow_airyShifted_eq (s : ℝ) (m : ℕ) :
    kernelTracePow (airyShiftedKernelFun s) m =
      kernelTracePow (airyHankelKernelFun s) (2 * m + 1) := by
  rw [kernelTracePow_def, kernelTracePow_def]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : 0 ≤ x := (Set.mem_Ioi.mp hx).le
  exact (iterKernel_airyHankel_odd s m hx0 hx0).symm

/-- Even powers of `airyHankelOp s` equal powers of `airyShiftedOp s`. -/
theorem airyHankelOp_pow_two_mul (s : ℝ) (m : ℕ) :
    (airyHankelOp s) ^ (2 * m) = (airyShiftedOp s) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, pow_succ, pow_succ, pow_succ, mul_assoc, ih]
    congr 1
    exact (airyShiftedOp_eq_comp s).symm

private lemma airyHankelOp_pow_airyVec_ae (s : ℝ) (n : ℕ) :
    (((airyHankelOp s) ^ n) (airyVec s) : AirySpace) =ᵐ[airyPosMeasure]
      fun x ↦ iterKernel (airyHankelKernelFun s) n (0, x) := by
  induction n with
  | zero =>
    filter_upwards [coeFn_airyVec s] with x hx
    rw [pow_zero, one_apply_eq_self, iterKernel_zero, airyHankelKernelFun_def, zero_add]
    exact hx
  | succ n ih =>
    rw [pow_succ']
    change (airyHankelOp s) (((airyHankelOp s) ^ n) (airyVec s)) =ᵐ[airyPosMeasure] _
    nth_rw 1 [airyHankelOp_def, airyHankelKernelL2_def]
    filter_upwards [coeFn_hilbertSchmidtIntegralCLM
        ((memLp_airyHankelKernelFun s).toLp (airyHankelKernelFun s))
        (((airyHankelOp s) ^ n) (airyVec s)),
      Measure.ae_ae_of_ae_prod (memLp_airyHankelKernelFun s).coeFn_toLp] with x hx hkx
    rw [hx, iterKernel_succ]
    refine integral_congr_ae ?_
    filter_upwards [hkx, ih] with u hku hnu
    rw [hku, hnu, airyHankelKernelFun_def, airyHankelKernelFun_def, add_comm x u, mul_comm]

/-- Zero-th iterated Hankel kernel at the origin equals `Real.airyAi s`. -/
theorem iterKernel_airyHankel_zero_origin (s : ℝ) :
    iterKernel (airyHankelKernelFun s) 0 (0, 0) = Real.airyAi s := by
  simp [iterKernel_zero, airyHankelKernelFun_def]

/-- `(n + 1)`-st iterated Hankel kernel at the origin equals `⟪a_s, B_s ^ n a_s⟫`. -/
theorem iterKernel_airyHankel_succ_origin (s : ℝ) (n : ℕ) :
    iterKernel (airyHankelKernelFun s) (n + 1) (0, 0) =
      ⟪airyVec s, ((airyHankelOp s) ^ n) (airyVec s)⟫_ℝ := by
  rw [iterKernel_succ, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_airyVec s, airyHankelOp_pow_airyVec_ae s n] with u hau hnu
  rw [hau, hnu, RCLike.inner_apply, conj_trivial, airyHankelKernelFun_def, add_zero, mul_comm]

/-- Odd iterated Hankel kernel at `(0, 0)`:
`iterKernel B_s (2m + 1) (0, 0) = ⟪a_s, K_s ^ m a_s⟫`. -/
theorem iterKernel_airyHankel_odd_origin (s : ℝ) (m : ℕ) :
    iterKernel (airyHankelKernelFun s) (2 * m + 1) (0, 0) =
      ⟪airyVec s, ((airyShiftedOp s) ^ m) (airyVec s)⟫_ℝ := by
  rw [iterKernel_airyHankel_succ_origin, airyHankelOp_pow_two_mul]

/-- Even iterated Hankel kernel at `(0, 0)`:
`iterKernel B_s (2m + 2) (0, 0) = ⟪b_s, K_s ^ m a_s⟫`. -/
theorem iterKernel_airyHankel_even_origin (s : ℝ) (m : ℕ) :
    iterKernel (airyHankelKernelFun s) (2 * m + 2) (0, 0) =
      ⟪airyBVec s, ((airyShiftedOp s) ^ m) (airyVec s)⟫_ℝ := by
  have hadj : ContinuousLinearMap.adjoint (airyHankelOp s) = airyHankelOp s :=
    ContinuousLinearMap.isSelfAdjoint_iff'.mp (isSelfAdjoint_airyHankelOp s)
  rw [show 2 * m + 2 = (2 * m + 1) + 1 by ring, iterKernel_airyHankel_succ_origin,
    pow_succ', airyHankelOp_pow_two_mul]
  change ⟪airyVec s, airyHankelOp s (((airyShiftedOp s) ^ m) (airyVec s))⟫_ℝ = _
  rw [← ContinuousLinearMap.adjoint_inner_left, hadj, airyHankelOp_airyVec]

/-! ### Telescoping domain-shift derivative of `kernelTracePow (airyHankelKernelFun s) n` -/

private lemma piFinSuccAbove_symm_eq {n : ℕ} (k : Fin (n + 1)) (p : ℝ × (Fin n → ℝ)) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) k).symm p =
      k.insertNth (α := fun _ ↦ ℝ) p.1 p.2 := rfl

private def hankelCyclicIntegrand (n : ℕ) (c : Fin (n + 1) → ℝ) (z : Fin (n + 1) → ℝ) : ℝ :=
  ∏ i : Fin (n + 1), Real.airyAi ((z i + c i) + (z (i + 1) + c (i + 1)))

private def hankelChainIntegrand : (n : ℕ) → ℝ → ℝ → ℝ → (Fin n → ℝ) → ℝ
  | 0, s, x, y, _ => Real.airyAi (x + y + s)
  | m + 1, s, x, y, t =>
      hankelChainIntegrand m s x (t (Fin.last m)) (Fin.init t) *
        Real.airyAi (t (Fin.last m) + y + s)

private def hankelShiftIntegral (n : ℕ) (c : Fin (n + 1) → ℝ) : ℝ :=
  ∫ z : Fin (n + 1) → ℝ, hankelCyclicIntegrand n c z ∂(Measure.pi fun _ ↦ airyPosMeasure)

private def hankelSliceIntegrand (n : ℕ) (k : Fin (n + 1)) (c : Fin (n + 1) → ℝ)
    (u : ℝ) (t : Fin n → ℝ) : ℝ :=
  hankelCyclicIntegrand n (Function.update c k 0) (k.insertNth (α := fun _ ↦ ℝ) u t)

private def hankelSliceIntegral (n : ℕ) (k : Fin (n + 1)) (c : Fin (n + 1) → ℝ) (u : ℝ) : ℝ :=
  ∫ t : Fin n → ℝ, hankelSliceIntegrand n k c u t ∂(Measure.pi fun _ ↦ airyPosMeasure)

private lemma abs_hankelCyclicIntegrand_le (n : ℕ) {C : ℝ}
    (hAi : ∀ x : ℝ, |Real.airyAi x| ≤ C * Real.exp (-1 * x))
    (c z : Fin (n + 1) → ℝ) :
    |hankelCyclicIntegrand n c z| ≤
      C ^ (n + 1) * Real.exp (-(2 : ℝ) * ∑ i : Fin (n + 1), c i) *
        ∏ i : Fin (n + 1), Real.exp (-(2 : ℝ) * z i) := by
  rw [hankelCyclicIntegrand, Finset.abs_prod]
  calc ∏ i : Fin (n + 1), |Real.airyAi ((z i + c i) + (z (i + 1) + c (i + 1)))|
      ≤ ∏ i : Fin (n + 1), (C * Real.exp (-1 * ((z i + c i) + (z (i + 1) + c (i + 1))))) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ hAi _
    _ = C ^ (n + 1) * Real.exp (∑ i : Fin (n + 1),
          (-1 * ((z i + c i) + (z (i + 1) + c (i + 1))))) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Real.exp_sum]
    _ = C ^ (n + 1) * Real.exp (-(2 : ℝ) * ∑ i : Fin (n + 1), c i) *
          ∏ i : Fin (n + 1), Real.exp (-(2 : ℝ) * z i) := by
        have hsum_z : ∑ i : Fin (n + 1), z (i + 1) = ∑ i : Fin (n + 1), z i :=
          Equiv.sum_comp (Equiv.addRight (1 : Fin (n + 1))) z
        have hsum_c : ∑ i : Fin (n + 1), c (i + 1) = ∑ i : Fin (n + 1), c i :=
          Equiv.sum_comp (Equiv.addRight (1 : Fin (n + 1))) c
        rw [mul_assoc, ← Real.exp_sum, ← Real.exp_add]
        congr 2
        simp_rw [neg_one_mul, neg_add, Finset.sum_add_distrib, Finset.sum_neg_distrib,
          ← Finset.mul_sum]
        rw [hsum_z, hsum_c]
        ring

private lemma integrable_hankelCyclicIntegrand (n : ℕ) (c : Fin (n + 1) → ℝ) :
    Integrable (hankelCyclicIntegrand n c) (Measure.pi fun _ : Fin (n + 1) ↦ airyPosMeasure) := by
  obtain ⟨C, _, hAi⟩ := exists_abs_real_airyAi_le_exp zero_lt_one
  have hcont : Continuous (hankelCyclicIntegrand n c) := by
    refine continuous_finsetProd _ fun i _ ↦ ?_
    exact Real.contDiff_airyAi.continuous.comp
      (((continuous_apply i).add continuous_const).add
        ((continuous_apply (i + 1)).add continuous_const))
  have hdom : Integrable (fun z : Fin (n + 1) → ℝ ↦
      (C ^ (n + 1) * Real.exp (-(2 : ℝ) * ∑ i : Fin (n + 1), c i)) *
        ∏ i : Fin (n + 1), Real.exp (-(2 : ℝ) * z i))
      (Measure.pi fun _ : Fin (n + 1) ↦ airyPosMeasure) :=
    (Integrable.fintype_prod
      (f := fun (_ : Fin (n + 1)) (u : ℝ) ↦ Real.exp (-(2 : ℝ) * u))
      (fun _ ↦ integrableOn_exp_neg_mul_Ioi_zero (by norm_num : (0 : ℝ) < 2))).const_mul _
  refine hdom.mono' hcont.aestronglyMeasurable (.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_hankelCyclicIntegrand_le n hAi c z

private lemma abs_hankelSliceIntegrand_le (n : ℕ) (k : Fin (n + 1)) {C : ℝ}
    (hAi : ∀ x : ℝ, |Real.airyAi x| ≤ C * Real.exp (-1 * x))
    (c : Fin (n + 1) → ℝ) (u : ℝ) (t : Fin n → ℝ) :
    |hankelSliceIntegrand n k c u t| ≤
      C ^ (n + 1) * Real.exp (-(2 : ℝ) * (u + ∑ j : Fin n, c (k.succAbove j))) *
        ∏ j : Fin n, Real.exp (-(2 : ℝ) * t j) := by
  rw [hankelSliceIntegrand]
  have h := abs_hankelCyclicIntegrand_le n hAi
    (Function.update c k 0) (k.insertNth (α := fun _ ↦ ℝ) u t)
  have hsum_c : ∑ i : Fin (n + 1), Function.update c k 0 i = ∑ j : Fin n, c (k.succAbove j) := by
    rw [Fin.sum_univ_succAbove _ k, Function.update_self, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Function.update_of_ne (Fin.succAbove_ne k j)]
  have hprod_t : ∏ i : Fin (n + 1), Real.exp (-(2 : ℝ) * k.insertNth (α := fun _ ↦ ℝ) u t i) =
      Real.exp (-(2 : ℝ) * u) * ∏ j : Fin n, Real.exp (-(2 : ℝ) * t j) := by
    rw [Fin.prod_univ_succAbove _ k, Fin.insertNth_apply_same]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Fin.insertNth_apply_succAbove]
  rw [hsum_c, hprod_t] at h
  refine h.trans_eq ?_
  rw [← mul_assoc, mul_assoc (C ^ (n + 1)), ← Real.exp_add]
  congr 3; ring

private lemma hankelChainIntegrand_eq_prod (n : ℕ) (s x y : ℝ) (t : Fin n → ℝ) :
    hankelChainIntegrand n s x y t =
      (∏ j : Fin n, Real.airyAi
        (Fin.cons (α := fun _ ↦ ℝ) x t j.castSucc + Fin.cons (α := fun _ ↦ ℝ) x t j.succ + s)) *
        Real.airyAi (Fin.cons (α := fun _ ↦ ℝ) x t (Fin.last n) + y + s) := by
  induction n generalizing y with
  | zero =>
    simp [hankelChainIntegrand]
  | succ m ih =>
    rw [hankelChainIntegrand, ih (t (Fin.last m)) (Fin.init t)]
    have hcons : ∀ i : Fin (m + 1),
        Fin.cons (α := fun _ ↦ ℝ) x (Fin.init t) i =
          Fin.cons (α := fun _ ↦ ℝ) x t i.castSucc := fun i ↦ by
      refine Fin.cases ?_ ?_ i
      · simp
      · intro j; simp [Fin.init]
    have hlast : Fin.cons (α := fun _ ↦ ℝ) x t (Fin.last (m + 1)) = t (Fin.last m) := by
      rw [← Fin.succ_last, Fin.cons_succ]
    rw [Fin.prod_univ_castSucc, hlast]
    congr 1
    congr 1
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [hcons j.castSucc, hcons j.succ]
      rfl
    · rw [hcons (Fin.last m)]
      have hsucc : (Fin.last m).succ = Fin.last (m + 1) := Fin.succ_last m
      rw [hsucc, hlast]

private lemma hankelChainIntegrand_diag_eq (n : ℕ) (s : ℝ) (z : Fin (n + 1) → ℝ) :
    hankelChainIntegrand n s (z 0) (z 0) (Fin.tail z) =
      hankelCyclicIntegrand n (fun _ ↦ s / 2) z := by
  rw [hankelChainIntegrand_eq_prod, hankelCyclicIntegrand, Fin.prod_univ_castSucc]
  have hcons : Fin.cons (α := fun _ ↦ ℝ) (z 0) (Fin.tail z) = z := Fin.cons_self_tail z
  rw [hcons]
  have hlast_add : Fin.last n + (1 : Fin (n + 1)) = 0 := by
    ext
    simp
  have hcast_add : ∀ j : Fin n, j.castSucc + (1 : Fin (n + 1)) = j.succ := fun j ↦ by
    ext
    simp only [Fin.val_add, Fin.val_castSucc, Fin.val_one', Fin.val_succ]
    have hjlt := j.isLt
    have hlt1 : 1 < n + 1 := by omega
    rw [Nat.mod_eq_of_lt hlt1]
    exact Nat.mod_eq_of_lt j.succ.isLt
  congr 1
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [hcast_add j]
    congr 1; ring
  · rw [hlast_add]
    congr 1; ring

private lemma integral_hankelChainIntegrand (n : ℕ) (s x y : ℝ) :
    ∫ t : Fin n → ℝ, hankelChainIntegrand n s x y t ∂(Measure.pi fun _ ↦ airyPosMeasure) =
      iterKernel (airyHankelKernelFun s) n (x, y) := by
  induction n generalizing y with
  | zero =>
    rw [Measure.pi_of_empty (fun _ : Fin 0 ↦ airyPosMeasure), integral_dirac,
      hankelChainIntegrand, iterKernel_zero, airyHankelKernelFun_def]
  | succ m ih =>
    have hmp := (measurePreserving_piFinSuccAbove
      (fun _ : Fin (m + 1) ↦ airyPosMeasure) (Fin.last m)).symm
    have hcomp := hmp.integral_comp' (g := fun t : Fin (m + 1) → ℝ ↦
      hankelChainIntegrand (m + 1) s x y t)
    have hprod_int : Integrable (fun p : ℝ × (Fin m → ℝ) ↦
        hankelChainIntegrand m s x p.1 p.2 * Real.airyAi (p.1 + y + s))
        (airyPosMeasure.prod (Measure.pi fun _ : Fin m ↦ airyPosMeasure)) := by
      obtain ⟨C, hC, hAi⟩ := exists_abs_real_airyAi_le_exp zero_lt_one
      have hcont : Continuous (fun p : ℝ × (Fin m → ℝ) ↦
          hankelChainIntegrand m s x p.1 p.2 * Real.airyAi (p.1 + y + s)) := by
        have h1 : Continuous (fun p : ℝ × (Fin m → ℝ) ↦ hankelChainIntegrand m s x p.1 p.2) := by
          simp_rw [hankelChainIntegrand_eq_prod]
          refine (continuous_finsetProd _ fun j _ ↦ ?_).mul ?_
          · have hcons_cont : ∀ i : Fin (m + 1),
                Continuous fun p : ℝ × (Fin m → ℝ) ↦ Fin.cons (α := fun _ ↦ ℝ) x p.2 i :=
              fun i ↦ Fin.cases continuous_const
                (fun r ↦ (continuous_apply r).comp continuous_snd) i
            exact Real.contDiff_airyAi.continuous.comp
              (((hcons_cont j.castSucc).add (hcons_cont j.succ)).add continuous_const)
          · have hlast_cont : Continuous fun p : ℝ × (Fin m → ℝ) ↦
                Fin.cons (α := fun _ ↦ ℝ) x p.2 (Fin.last m) :=
              Fin.cases continuous_const (fun r ↦ (continuous_apply r).comp continuous_snd)
                (Fin.last m)
            exact Real.contDiff_airyAi.continuous.comp
              ((hlast_cont.add continuous_fst).add continuous_const)
        exact h1.mul (Real.contDiff_airyAi.continuous.comp
          ((continuous_fst.add continuous_const).add continuous_const))
      have hdom : Integrable (fun p : ℝ × (Fin m → ℝ) ↦
          (C ^ (m + 2) * Real.exp (-1 * (x + y + (m + 2 : ℝ) * s))) *
            (Real.exp (-(2 : ℝ) * p.1) * ∏ j : Fin m, Real.exp (-(2 : ℝ) * p.2 j)))
          (airyPosMeasure.prod (Measure.pi fun _ : Fin m ↦ airyPosMeasure)) :=
        ((integrableOn_exp_neg_mul_Ioi_zero (by norm_num : (0 : ℝ) < 2)).mul_prod
          (Integrable.fintype_prod
            (f := fun (_ : Fin m) (u : ℝ) ↦ Real.exp (-(2 : ℝ) * u))
            (fun _ ↦ integrableOn_exp_neg_mul_Ioi_zero (by norm_num : (0 : ℝ) < 2)))).const_mul _
      refine hdom.mono' hcont.aestronglyMeasurable (.of_forall fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, hankelChainIntegrand_eq_prod, abs_mul, Finset.abs_prod]
      let w : Fin (m + 1) → ℝ := Fin.cons (α := fun _ ↦ ℝ) x p.2
      have hprod_le : (∏ j : Fin m, |Real.airyAi (w j.castSucc + w j.succ + s)|) *
            |Real.airyAi (w (Fin.last m) + p.1 + s)| * |Real.airyAi (p.1 + y + s)| ≤
          (∏ j : Fin m, (C * Real.exp (-1 * (w j.castSucc + w j.succ + s)))) *
            (C * Real.exp (-1 * (w (Fin.last m) + p.1 + s))) *
            (C * Real.exp (-1 * (p.1 + y + s))) :=
        mul_le_mul (mul_le_mul (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ hAi _)
          (hAi _) (abs_nonneg _) (by positivity)) (hAi _) (abs_nonneg _) (by positivity)
      refine hprod_le.trans_eq ?_
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.exp_sum, ← Real.exp_sum]
      have hsum_w : (∑ j : Fin m, (w j.castSucc + w j.succ)) + w (Fin.last m) =
          x + 2 * ∑ j : Fin m, p.2 j := by
        rw [Finset.sum_add_distrib]
        have h1 : (∑ j : Fin m, w j.castSucc) + w (Fin.last m) = ∑ i : Fin (m + 1), w i :=
          (Fin.sum_univ_castSucc w).symm
        have h2 : ∑ i : Fin (m + 1), w i = x + ∑ j : Fin m, p.2 j := by
          rw [Fin.sum_univ_succ]; simp [w]
        have h3 : ∑ j : Fin m, w j.succ = ∑ j : Fin m, p.2 j := by
          refine Finset.sum_congr rfl fun j _ ↦ by simp [w]
        linarith
      calc C ^ m * Real.exp (∑ j : Fin m, -1 * (w j.castSucc + w j.succ + s)) *
              (C * Real.exp (-1 * (w (Fin.last m) + p.1 + s))) *
              (C * Real.exp (-1 * (p.1 + y + s)))
          = C ^ (m + 2) * (Real.exp (∑ j : Fin m, -1 * (w j.castSucc + w j.succ + s)) *
              Real.exp (-1 * (w (Fin.last m) + p.1 + s)) *
              Real.exp (-1 * (p.1 + y + s))) := by ring
        _ = C ^ (m + 2) * Real.exp (-1 * (x + y + (m + 2 : ℝ) * s)) *
              (Real.exp (-(2 : ℝ) * p.1) * Real.exp (∑ j : Fin m, -(2 : ℝ) * p.2 j)) := by
            rw [mul_assoc (C ^ (m + 2)), ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
              ← Real.exp_add]
            congr 2
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
            linarith
    rw [← hcomp]
    have hpt : ∀ p : ℝ × (Fin m → ℝ),
        hankelChainIntegrand (m + 1) s x y
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)).symm p) =
        hankelChainIntegrand m s x p.1 p.2 * Real.airyAi (p.1 + y + s) := fun p ↦ by
      rw [piFinSuccAbove_symm_eq, hankelChainIntegrand, Fin.insertNth_apply_same]
      have hinit : Fin.init ((Fin.last m).insertNth (α := fun _ ↦ ℝ) p.1 p.2) = p.2 := by
        ext j
        simp only [Fin.init]
        have hcast : j.castSucc = (Fin.last m).succAbove j := by
          rw [Fin.succAbove_last]
        rw [hcast, Fin.insertNth_apply_succAbove]
      rw [hinit]
    simp_rw [hpt]
    rw [integral_prod _ hprod_int, iterKernel_succ]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only
    rw [integral_mul_const, ih u, airyHankelKernelFun_def]

private lemma kernelTracePow_airyHankel_eq_hankelShiftIntegral (n : ℕ) (s : ℝ) :
    kernelTracePow (airyHankelKernelFun s) n = hankelShiftIntegral n (fun _ ↦ s / 2) := by
  rw [kernelTracePow_def, hankelShiftIntegral]
  have hmp := (measurePreserving_piFinSuccAbove
    (fun _ : Fin (n + 1) ↦ airyPosMeasure) (0 : Fin (n + 1))).symm
  rw [← hmp.integral_comp' (g := hankelCyclicIntegrand n (fun _ ↦ s / 2))]
  have hmp_int := hmp.integrable_comp_of_integrable
    (integrable_hankelCyclicIntegrand n (fun _ ↦ s / 2))
  have hpt : ∀ p : ℝ × (Fin n → ℝ),
      hankelCyclicIntegrand n (fun _ ↦ s / 2)
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm p) =
      hankelCyclicIntegrand n (fun _ ↦ s / 2) (Fin.cons (α := fun _ ↦ ℝ) p.1 p.2) := fun p ↦ by
    simp [piFinSuccAbove_symm_eq]
  have hint_prod : Integrable (fun p : ℝ × (Fin n → ℝ) ↦
      hankelCyclicIntegrand n (fun _ ↦ s / 2) (Fin.cons (α := fun _ ↦ ℝ) p.1 p.2))
      (airyPosMeasure.prod (Measure.pi fun _ : Fin n ↦ airyPosMeasure)) :=
    hmp_int.congr (.of_forall hpt)
  simp_rw [hpt]
  rw [integral_prod _ hint_prod]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [← integral_hankelChainIntegrand n s x x]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  have hz := hankelChainIntegrand_diag_eq n s (Fin.cons (α := fun _ ↦ ℝ) x t)
  simpa only [Fin.cons_zero, Fin.tail_cons] using hz

private lemma hankelCyclicIntegrand_insertNth_eq_slice (n : ℕ) (k : Fin (n + 1))
    (c : Fin (n + 1) → ℝ) (x : ℝ) (t : Fin n → ℝ) :
    hankelCyclicIntegrand n c (k.insertNth (α := fun _ ↦ ℝ) x t) =
      hankelSliceIntegrand n k c (x + c k) t := by
  rw [hankelSliceIntegrand, hankelCyclicIntegrand, hankelCyclicIntegrand]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hcoord : ∀ j : Fin (n + 1),
      k.insertNth (α := fun _ ↦ ℝ) x t j + c j =
        k.insertNth (α := fun _ ↦ ℝ) (x + c k) t j + Function.update c k 0 j := fun j ↦ by
    by_cases hjk : j = k
    · subst hjk; simp
    · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hjk
      simp
  rw [hcoord i, hcoord (i + 1)]

private lemma hankelShiftIntegral_eq_integral_slice (n : ℕ) (k : Fin (n + 1))
    (c : Fin (n + 1) → ℝ) :
    hankelShiftIntegral n c = ∫ u in Set.Ioi (c k), hankelSliceIntegral n k c u := by
  rw [hankelShiftIntegral]
  have hmp := (measurePreserving_piFinSuccAbove
    (fun _ : Fin (n + 1) ↦ airyPosMeasure) k).symm
  rw [← hmp.integral_comp' (g := hankelCyclicIntegrand n c)]
  have hmp_int := hmp.integrable_comp_of_integrable (integrable_hankelCyclicIntegrand n c)
  have hpt : ∀ p : ℝ × (Fin n → ℝ),
      hankelCyclicIntegrand n c
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) k).symm p) =
      hankelSliceIntegrand n k c (p.1 + c k) p.2 := fun p ↦ by
    rw [piFinSuccAbove_symm_eq]
    exact hankelCyclicIntegrand_insertNth_eq_slice n k c p.1 p.2
  have hint : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ hankelSliceIntegrand n k c (p.1 + c k) p.2)
      (airyPosMeasure.prod (Measure.pi fun _ : Fin n ↦ airyPosMeasure)) :=
    hmp_int.congr (.of_forall hpt)
  simp_rw [hpt]
  rw [integral_prod _ hint]
  exact integral_Ioi_add_right_eq (hankelSliceIntegral n k c) (c k)

private lemma integrableOn_hankelSliceIntegral (n : ℕ) (k : Fin (n + 1)) (c : Fin (n + 1) → ℝ)
    (a : ℝ) :
    IntegrableOn (hankelSliceIntegral n k c) (Set.Ioi a) volume := by
  let c' : Fin (n + 1) → ℝ := Function.update c k a
  have hslice_eq : hankelSliceIntegral n k c' = hankelSliceIntegral n k c := by
    ext u
    simp only [hankelSliceIntegral, hankelSliceIntegrand, c', Function.update_idem]
  rw [← hslice_eq]
  have hmp := (measurePreserving_piFinSuccAbove
    (fun _ : Fin (n + 1) ↦ airyPosMeasure) k).symm
  have hint : Integrable (fun p : ℝ × (Fin n → ℝ) ↦
      hankelSliceIntegrand n k c' (p.1 + a) p.2)
      (airyPosMeasure.prod (Measure.pi fun _ : Fin n ↦ airyPosMeasure)) := by
    have h1 := hmp.integrable_comp_of_integrable (integrable_hankelCyclicIntegrand n c')
    refine h1.congr (.of_forall fun p ↦ ?_)
    have hck : c' k = a := Function.update_self k a c
    change hankelCyclicIntegrand n c'
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) k).symm p) = _
    rw [piFinSuccAbove_symm_eq]
    simpa only [hck] using hankelCyclicIntegrand_insertNth_eq_slice n k c' p.1 p.2
  have hint_x : Integrable (fun x : ℝ ↦ hankelSliceIntegral n k c' (x + a)) airyPosMeasure :=
    hint.integral_prod_left
  exact (measurePreserving_add_right_Ioi a).integrable_comp_emb
    (MeasurableEquiv.addRight a).measurableEmbedding |>.mp hint_x

private lemma hankelSliceIntegral_at_const (n : ℕ) (k : Fin (n + 1)) (a : ℝ) :
    hankelSliceIntegral n k (fun _ ↦ a) a = iterKernel (airyHankelKernelFun (2 * a)) n (0, 0) := by
  let e_full : Fin (n + 1) ≃ Fin (n + 1) := Equiv.addRight k
  have he0 : e_full 0 = k := zero_add k
  have hne : ∀ j : Fin n, e_full j.succ ≠ k := fun j h ↦ by
    have h1 : j.succ = 0 := e_full.injective (h.trans he0.symm)
    exact Fin.succ_ne_zero j h1
  let e_fun : Fin n → Fin n := fun j ↦ (Fin.exists_succAbove_eq (hne j)).choose
  have he_spec : ∀ j : Fin n, k.succAbove (e_fun j) = e_full j.succ :=
    fun j ↦ (Fin.exists_succAbove_eq (hne j)).choose_spec
  have he_inj : Function.Injective e_fun := fun j₁ j₂ h ↦ by
    have h1 : e_full j₁.succ = e_full j₂.succ := by rw [← he_spec j₁, ← he_spec j₂, h]
    exact Fin.succ_injective _ (e_full.injective h1)
  let e : Fin n ≃ Fin n := Equiv.ofBijective e_fun (Finite.injective_iff_bijective.mp he_inj)
  have hmp : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) e).symm
      (Measure.pi fun _ : Fin n ↦ airyPosMeasure)
      (Measure.pi fun _ : Fin n ↦ airyPosMeasure) :=
    (measurePreserving_piCongrLeft (fun _ : Fin n ↦ airyPosMeasure) e).symm
  rw [hankelSliceIntegral, ← integral_hankelChainIntegrand n (2 * a) 0 0]
  have hstep1 : ∀ t : Fin n → ℝ,
      hankelSliceIntegrand n k (fun _ ↦ a) a t =
        hankelCyclicIntegrand n (fun _ ↦ a) (Fin.cons (α := fun _ ↦ ℝ) 0 (t ∘ e)) := fun t ↦ by
    have h0 : hankelSliceIntegrand n k (fun _ ↦ a) a t =
        hankelCyclicIntegrand n (fun _ ↦ a) (k.insertNth (α := fun _ ↦ ℝ) 0 t) := by
      have h := hankelCyclicIntegrand_insertNth_eq_slice n k (fun _ ↦ a) 0 t
      simpa only [zero_add] using h.symm
    rw [h0, hankelCyclicIntegrand, hankelCyclicIntegrand]
    refine (Fintype.prod_equiv e_full _ _ fun i ↦ ?_).symm
    have hshift : e_full (i + 1) = e_full i + 1 := by
      simp only [e_full, Equiv.coe_addRight]; exact add_right_comm i 1 k
    have hval : ∀ m : Fin (n + 1),
        Fin.cons (α := fun _ ↦ ℝ) 0 (t ∘ e) m =
          k.insertNth (α := fun _ ↦ ℝ) 0 t (e_full m) := fun m ↦ by
      refine Fin.cases ?_ ?_ m
      · simp [he0]
      · intro j
        rw [Fin.cons_succ, ← he_spec j, Fin.insertNth_apply_succAbove]
        rfl
    rw [hval i, hval (i + 1), hshift]
  simp_rw [hstep1]
  have hcomp := hmp.integral_comp'
    (g := fun t' : Fin n → ℝ ↦ hankelCyclicIntegrand n (fun _ ↦ a) (Fin.cons (α := fun _ ↦ ℝ) 0 t'))
  have hpi_symm : ∀ x : Fin n → ℝ,
      (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) e).symm x = x ∘ e := fun _ ↦ rfl
  simp_rw [hpi_symm] at hcomp
  rw [hcomp]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  have hcons_eq : hankelCyclicIntegrand n (fun _ ↦ a) (Fin.cons (α := fun _ ↦ ℝ) 0 t) =
      hankelChainIntegrand n (2 * a) 0 0 t := by
    have hz := hankelChainIntegrand_diag_eq n (2 * a) (Fin.cons (α := fun _ ↦ ℝ) 0 t)
    have hhalf : (2 * a) / 2 = a := by ring
    simpa only [Fin.cons_zero, Fin.tail_cons, hhalf] using hz.symm
  exact hcons_eq

private lemma continuousAt_finsetProd {ι α : Type*} [TopologicalSpace α] {x : α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun a ↦ ∏ i ∈ s, f i a) x := by
  induction s using Finset.cons_induction with
  | empty => simpa using continuousAt_const
  | cons a s has ih =>
    simp_rw [Finset.prod_cons]
    exact (hf a (Finset.mem_cons_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma continuousAt_hankelSliceIntegral (n : ℕ) (k : Fin (n + 1)) (a : ℝ)
    (c : ℝ → Fin (n + 1) → ℝ) (hc : ContinuousAt c a) (hca : c a = fun _ ↦ a) :
    ContinuousAt (fun p : ℝ × ℝ ↦ hankelSliceIntegral n k (c p.1) p.2) (a, a) := by
  obtain ⟨C, hC, hAi⟩ := exists_abs_real_airyAi_le_exp zero_lt_one
  have hc_coord : ∀ j : Fin n, ContinuousAt (fun b : ℝ ↦ c b (k.succAbove j)) a := fun j ↦
    (continuous_apply (k.succAbove j)).continuousAt.comp hc
  have hbd_c : ∀ᶠ b in 𝓝 a, ∀ j : Fin n, a - 1 ≤ c b (k.succAbove j) := by
    have hfin : ∀ j : Fin n, ∀ᶠ b in 𝓝 a, a - 1 < c b (k.succAbove j) := fun j ↦
      (hc_coord j).eventually (lt_mem_nhds (by dsimp only; rw [hca]; linarith))
    have hall : ∀ᶠ b in 𝓝 a, ∀ j ∈ (Finset.univ : Finset (Fin n)),
        a - 1 < c b (k.succAbove j) := (Filter.eventually_all_finset _).mpr fun j _ ↦ hfin j
    filter_upwards [hall] with b hb j
    exact (hb j (Finset.mem_univ j)).le
  have hbd_p : ∀ᶠ p : ℝ × ℝ in 𝓝 (a, a),
      (∀ j : Fin n, a - 1 ≤ c p.1 (k.succAbove j)) ∧ a - 1 ≤ p.2 := by
    have h1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (a, a), ∀ j : Fin n, a - 1 ≤ c p.1 (k.succAbove j) :=
      (continuous_fst.continuousAt (x := (a, a))).eventually hbd_c
    have h2 : ∀ᶠ p : ℝ × ℝ in 𝓝 (a, a), a - 1 < p.2 :=
      (continuous_snd.continuousAt (x := (a, a))).eventually (lt_mem_nhds (by linarith))
    filter_upwards [h1, h2] with p hp1 hp2
    exact ⟨hp1, hp2.le⟩
  let bound : (Fin n → ℝ) → ℝ := fun t ↦
    (C ^ (n + 1) * Real.exp (-(2 : ℝ) * ((n + 1 : ℝ) * (a - 1)))) *
      ∏ j : Fin n, Real.exp (-(2 : ℝ) * t j)
  have hbound_int : Integrable bound (Measure.pi fun _ : Fin n ↦ airyPosMeasure) :=
    (Integrable.fintype_prod
      (f := fun (_ : Fin n) (u : ℝ) ↦ Real.exp (-(2 : ℝ) * u))
      (fun _ ↦ integrableOn_exp_neg_mul_Ioi_zero (by norm_num : (0 : ℝ) < 2))).const_mul _
  refine continuousAt_of_dominated (bound := bound) ?_ ?_ hbound_int ?_
  · refine Eventually.of_forall fun p ↦ ?_
    have hcont_t : Continuous fun t : Fin n → ℝ ↦ hankelSliceIntegrand n k (c p.1) p.2 t := by
      simp only [hankelSliceIntegrand, hankelCyclicIntegrand]
      refine continuous_finsetProd _ fun i _ ↦ ?_
      have hins : ∀ m : Fin (n + 1),
          Continuous fun t : Fin n → ℝ ↦ k.insertNth (α := fun _ ↦ ℝ) p.2 t m := fun m ↦ by
        by_cases hmk : m = k
        · subst hmk; simpa using continuous_const
        · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hmk
          simpa using continuous_apply r
      exact Real.contDiff_airyAi.continuous.comp
        (((hins i).add continuous_const).add ((hins (i + 1)).add continuous_const))
    exact hcont_t.aestronglyMeasurable
  · filter_upwards [hbd_p] with p ⟨hp1, hp2⟩
    refine Eventually.of_forall fun t ↦ ?_
    rw [Real.norm_eq_abs]
    have hsum_ge : (n + 1 : ℝ) * (a - 1) ≤ p.2 + ∑ j : Fin n, c p.1 (k.succAbove j) := by
      have h1 : (n : ℝ) * (a - 1) ≤ ∑ j : Fin n, c p.1 (k.succAbove j) := by
        calc (n : ℝ) * (a - 1) = ∑ _j : Fin n, (a - 1) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ ∑ j : Fin n, c p.1 (k.succAbove j) := Finset.sum_le_sum fun j _ ↦ hp1 j
      linarith
    calc |hankelSliceIntegrand n k (c p.1) p.2 t|
        ≤ C ^ (n + 1) * Real.exp (-(2 : ℝ) * (p.2 + ∑ j : Fin n, c p.1 (k.succAbove j))) *
            ∏ j : Fin n, Real.exp (-(2 : ℝ) * t j) :=
          abs_hankelSliceIntegrand_le n k hAi (c p.1) p.2 t
      _ ≤ bound t := by
          dsimp only [bound]
          refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  · refine Eventually.of_forall fun t ↦ ?_
    simp only [hankelSliceIntegrand, hankelCyclicIntegrand]
    refine continuousAt_finsetProd _ fun i _ ↦ ?_
    have hcoord_cont : ∀ m : Fin (n + 1), ContinuousAt
        (fun p : ℝ × ℝ ↦
          k.insertNth (α := fun _ ↦ ℝ) p.2 t m + Function.update (c p.1) k 0 m) (a, a) :=
      fun m ↦ by
        by_cases hmk : m = k
        · subst hmk
          simpa using continuous_snd.continuousAt
        · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hmk
          simp only [Fin.insertNth_apply_succAbove, Function.update_of_ne hmk]
          have hc_fst : ContinuousAt (fun p : ℝ × ℝ ↦ c p.1 (k.succAbove r)) (a, a) :=
            ContinuousAt.comp (g := fun s ↦ c s (k.succAbove r)) (hc_coord r)
              continuous_fst.continuousAt
          exact continuousAt_const.add hc_fst
    exact Real.contDiff_airyAi.continuous.continuousAt.comp
      ((hcoord_cont i).add (hcoord_cont (i + 1)))

private lemma fin_sum_univ_sub {n : ℕ} (f : Fin (n + 1) → ℝ) :
    ∑ k : Fin n, (f k.succ - f k.castSucc) = f (Fin.last n) - f 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp_rw [Fin.succ_castSucc]
    rw [ih (fun i ↦ f i.castSucc)]
    simp only [Fin.succ_last, Fin.castSucc_zero]
    ring

/-- **Exact trace derivative of Hankel Airy powers**:
$$\frac{d}{ds} \mathrm{tr}(B_s^{n+1}) = -\frac{n+1}{2} B_s^{n+1}(0, 0).$$
-/
theorem hasDerivAt_kernelTracePow_airyHankel (n : ℕ) (s₀ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ kernelTracePow (airyHankelKernelFun s) n)
      (-(((n + 1 : ℕ) : ℝ) / 2) * iterKernel (airyHankelKernelFun s₀) n (0, 0)) s₀ := by
  have hshift_deriv : ∀ a : ℝ,
      HasDerivAt (fun b : ℝ ↦ hankelShiftIntegral n (fun _ ↦ b))
        (-((n + 1 : ℕ) : ℝ) * iterKernel (airyHankelKernelFun (2 * a)) n (0, 0)) a := by
    intro a
    let stepC : Fin (n + 2) → ℝ → Fin (n + 1) → ℝ := fun r b i ↦
      if (i : ℕ) < (r : ℕ) then b else a
    have hstep_zero : ∀ b, stepC 0 b = fun _ ↦ a := fun b ↦ by
      ext i; simp [stepC]
    have hstep_last : ∀ b, stepC (Fin.last (n + 1)) b = fun _ ↦ b := fun b ↦ by
      ext i; simp [stepC, i.isLt]
    have hstep_succ : ∀ (k : Fin (n + 1)) (b : ℝ),
        stepC k.succ b = Function.update (stepC k.castSucc b) k b := fun k b ↦ by
      ext i
      by_cases hik : i = k
      · subst hik; simp [stepC]
      · rw [Function.update_of_ne hik]
        simp only [stepC, Fin.val_succ, Fin.val_castSucc]
        have hval : (i : ℕ) ≠ (k : ℕ) := fun h ↦ hik (Fin.ext h)
        by_cases hlt : (i : ℕ) < (k : ℕ)
        · have hlt2 : (i : ℕ) < (k : ℕ) + 1 := by omega
          simp [hlt, hlt2]
        · have hlt2 : ¬ ((i : ℕ) < (k : ℕ) + 1) := by omega
          simp [hlt, hlt2]
    have hstep_diff : ∀ (k : Fin (n + 1)) (b : ℝ),
        hankelShiftIntegral n (stepC k.succ b) - hankelShiftIntegral n (stepC k.castSucc b) =
          -∫ u in a..b, hankelSliceIntegral n k (stepC k.castSucc b) u := fun k b ↦ by
      rw [hstep_succ k b, hankelShiftIntegral_eq_integral_slice n k,
        hankelShiftIntegral_eq_integral_slice n k]
      have hck : stepC k.castSucc b k = a := by simp [stepC]
      have hupk : Function.update (stepC k.castSucc b) k b k = b := by simp
      have hslice : hankelSliceIntegral n k (Function.update (stepC k.castSucc b) k b) =
          hankelSliceIntegral n k (stepC k.castSucc b) := by
        ext u; simp [hankelSliceIntegral, hankelSliceIntegrand, Function.update_idem]
      rw [hck, hupk, hslice]
      have hint_a := integrableOn_hankelSliceIntegral n k (stepC k.castSucc b) a
      have hint_b := integrableOn_hankelSliceIntegral n k (stepC k.castSucc b) b
      have hsub := intervalIntegral.integral_Ioi_sub_Ioi' hint_a hint_b
      linarith
    have hterm_deriv : ∀ k : Fin (n + 1),
        HasDerivAt (fun b : ℝ ↦
          hankelShiftIntegral n (stepC k.succ b) - hankelShiftIntegral n (stepC k.castSucc b))
          (-iterKernel (airyHankelKernelFun (2 * a)) n (0, 0)) a := fun k ↦ by
      rw [hasDerivAt_iff_tendsto_slope]
      have hcont_c : ContinuousAt (fun b : ℝ ↦ stepC k.castSucc b) a := by
        refine continuousAt_pi.mpr fun i ↦ ?_
        dsimp only [stepC]
        split_ifs
        · exact continuousAt_id
        · exact continuousAt_const
      have hca : stepC k.castSucc a = fun _ ↦ a := by ext i; simp [stepC]
      have hcont_sl : ContinuousAt
          (fun p : ℝ × ℝ ↦ hankelSliceIntegral n k (stepC k.castSucc p.1) p.2) (a, a) :=
        continuousAt_hankelSliceIntegral n k a (fun b ↦ stepC k.castSucc b) hcont_c hca
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont_sl (ε / 2) (half_pos hε)
      have hmem : ∀ᶠ b in 𝓝[≠] a, b ∈ Metric.ball a δ ∧ b ≠ a :=
        Filter.Eventually.and (nhdsWithin_le_nhds (Metric.ball_mem_nhds a hδ)) self_mem_nhdsWithin
      filter_upwards [hmem] with b ⟨hb_ball, hne⟩
      have hval_a : hankelSliceIntegral n k (stepC k.castSucc a) a =
          iterKernel (airyHankelKernelFun (2 * a)) n (0, 0) := by
        rw [hca]; exact hankelSliceIntegral_at_const n k a
      have hstep_a : hankelShiftIntegral n (stepC k.succ a) -
          hankelShiftIntegral n (stepC k.castSucc a) = 0 := by
        have h1 : stepC k.succ a = fun _ ↦ a := by ext i; simp [stepC]
        rw [h1, hca, sub_self]
      have hslope_eq : slope (fun x : ℝ ↦
          hankelShiftIntegral n (stepC k.succ x) - hankelShiftIntegral n (stepC k.castSucc x))
          a b - (-iterKernel (airyHankelKernelFun (2 * a)) n (0, 0)) =
          -((b - a)⁻¹ * ∫ u in a..b,
            (hankelSliceIntegral n k (stepC k.castSucc b) u -
              iterKernel (airyHankelKernelFun (2 * a)) n (0, 0))) := by
        rw [slope_def_field, hstep_a, sub_zero, hstep_diff k b]
        have hint_sl : IntervalIntegrable (hankelSliceIntegral n k (stepC k.castSucc b))
            volume a b := by
          rw [intervalIntegrable_iff]
          have h1 := integrableOn_hankelSliceIntegral n k (stepC k.castSucc b) (min a b)
          refine h1.mono_set ?_
          intro u hu
          rw [Set.mem_uIoc] at hu
          rcases hu with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Set.mem_Ioi.mpr (lt_of_le_of_lt (min_le_left a b) h1)
          · exact Set.mem_Ioi.mpr (lt_of_le_of_lt (min_le_right a b) h1)
        rw [intervalIntegral.integral_sub hint_sl intervalIntegrable_const,
          intervalIntegral.integral_const, smul_eq_mul]
        have hba : b - a ≠ 0 := sub_ne_zero.mpr hne
        field_simp [hba]
        ring
      rw [dist_eq_norm, hslope_eq, norm_neg, norm_mul, Real.norm_eq_abs, abs_inv]
      have hsub_bd : ∀ u ∈ Set.uIoc a b,
          ‖hankelSliceIntegral n k (stepC k.castSucc b) u -
            iterKernel (airyHankelKernelFun (2 * a)) n (0, 0)‖ ≤ ε / 2 := by
        intro u hu
        have hub : |u - a| ≤ |b - a| := by
          rcases le_total a b with hab | hba
          · rw [Set.uIoc_of_le hab] at hu
            rw [abs_of_nonneg (sub_nonneg.mpr hu.1.le), abs_of_nonneg (sub_nonneg.mpr hab)]
            linarith [hu.2]
          · rw [Set.uIoc_of_ge hba] at hu
            rw [abs_of_nonpos (sub_nonpos.mpr hu.2), abs_of_nonpos (sub_nonpos.mpr hba)]
            linarith [hu.1]
        have hp_dist : dist (b, u) (a, a) < δ := by
          rw [Metric.mem_ball] at hb_ball
          rw [Prod.dist_eq, max_lt_iff]
          refine ⟨hb_ball, ?_⟩
          rw [Real.dist_eq] at hb_ball ⊢
          exact lt_of_le_of_lt hub hb_ball
        have hlt := hball hp_dist
        rw [hval_a, dist_eq_norm] at hlt
        exact hlt.le
      have hba_pos : 0 < |b - a| := abs_pos.mpr (sub_ne_zero.mpr hne)
      have hint_le : ‖∫ u in a..b,
          (hankelSliceIntegral n k (stepC k.castSucc b) u -
            iterKernel (airyHankelKernelFun (2 * a)) n (0, 0))‖ ≤ (ε / 2) * |b - a| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hsub_bd
      calc |b - a|⁻¹ * ‖∫ u in a..b,
              (hankelSliceIntegral n k (stepC k.castSucc b) u -
                iterKernel (airyHankelKernelFun (2 * a)) n (0, 0))‖
          ≤ |b - a|⁻¹ * ((ε / 2) * |b - a|) :=
            mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hba_pos.le)
        _ = ε / 2 := by field_simp [hba_pos.ne']
        _ < ε := half_lt_self hε
    have hsum_deriv : HasDerivAt (fun b : ℝ ↦
        ∑ k : Fin (n + 1),
          (hankelShiftIntegral n (stepC k.succ b) - hankelShiftIntegral n (stepC k.castSucc b)))
        (∑ _k : Fin (n + 1), -iterKernel (airyHankelKernelFun (2 * a)) n (0, 0)) a :=
      HasDerivAt.fun_sum fun k _ ↦ hterm_deriv k
    have htelesc : (fun b : ℝ ↦
        ∑ k : Fin (n + 1),
          (hankelShiftIntegral n (stepC k.succ b) - hankelShiftIntegral n (stepC k.castSucc b))) =
        fun b : ℝ ↦ hankelShiftIntegral n (fun _ ↦ b) - hankelShiftIntegral n (fun _ ↦ a) := by
      ext b
      have htel := fin_sum_univ_sub (fun r : Fin (n + 2) ↦ hankelShiftIntegral n (stepC r b))
      rw [hstep_last b, hstep_zero b] at htel
      exact htel
    rw [htelesc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_deriv
    have hadd := hsum_deriv.add_const (hankelShiftIntegral n (fun _ ↦ a))
    simpa only [sub_add_cancel, mul_neg, neg_mul] using hadd
  have hcomp := (hshift_deriv (s₀ / 2)).comp s₀ ((hasDerivAt_id s₀).div_const 2)
  have hfun : (fun b : ℝ ↦ hankelShiftIntegral n (fun _ ↦ b)) ∘ (fun s : ℝ ↦ s / 2) =
      fun s : ℝ ↦ kernelTracePow (airyHankelKernelFun s) n := by
    ext s
    exact (kernelTracePow_airyHankel_eq_hankelShiftIntegral n s).symm
  change HasDerivAt ((fun b : ℝ ↦ hankelShiftIntegral n (fun _ ↦ b)) ∘ fun s : ℝ ↦ s / 2) _ s₀
    at hcomp
  rw [hfun] at hcomp
  refine hcomp.congr_deriv ?_
  have h2 : 2 * (s₀ / 2) = s₀ := by ring
  rw [h2]; ring

/-- Exact trace derivative for powers of the shifted Airy kernel `K_s`:
`d/ds tr(K_s^{m+1}) = -(m + 1) * ⟪a_s, K_s ^ m a_s⟫`. -/
theorem hasDerivAt_kernelTracePow_airyShifted (m : ℕ) (s₀ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ kernelTracePow (airyShiftedKernelFun s) m)
      (-((m + 1 : ℕ) : ℝ) * ⟪airyVec s₀, ((airyShiftedOp s₀) ^ m) (airyVec s₀)⟫_ℝ) s₀ := by
  have hfun : (fun s : ℝ ↦ kernelTracePow (airyShiftedKernelFun s) m) =
      fun s : ℝ ↦ kernelTracePow (airyHankelKernelFun s) (2 * m + 1) :=
    funext fun s ↦ kernelTracePow_airyShifted_eq s m
  rw [hfun]
  refine (hasDerivAt_kernelTracePow_airyHankel (2 * m + 1) s₀).congr_deriv ?_
  rw [iterKernel_airyHankel_odd_origin]
  push_cast
  ring

end ProbabilityTheory
