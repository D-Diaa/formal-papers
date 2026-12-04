module

public import PaperLib.Analysis.Coagulation.SecondMoment

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Triangular Uniqueness, Riccati Equation, and Gelation-Time Bounds

This module continues the analysis of the spatial multiplicative Smoluchowski coagulation
equations from `PaperLib.Analysis.Coagulation.Spatial`,
`PaperLib.Analysis.Coagulation.ThirdMoment`, and
`PaperLib.Analysis.Coagulation.SecondMoment`. It establishes the triangular recursive linear ODE
and explicit integral representation with solution uniqueness under condition (A1), the Riccati ODE
for $M_2(t)$ characterizing the gelation time $t_{\mathrm{gel}}$, and general kernel bounds
together with the constant-kernel equality criterion.

## Main declarations

* `Coagulation.localDepletionRate`, `Coagulation.triangularSource`,
  `Coagulation.hasDerivWithinAt_add_mul_localDepletionRate`,
  `Coagulation.eq_exp_neg_mul_integral_triangularSource`,
  `Coagulation.eqOn_of_isSpatialCoagSol_eqOn_zero`: triangular linear ODE, explicit recursive
  integral formula, and solution uniqueness under (A1).
* `Coagulation.normSecondMoment`, `Coagulation.effectiveRate`,
  `Coagulation.hasDerivWithinAt_globalMoment_two_eq_effectiveRate`,
  `Coagulation.inv_globalMoment_two_eq`, `Coagulation.gelationTime_eq_sInf_integral_effectiveRate`:
  Riccati ODE for $M_2(t)$ and exact characterization of $t_{\mathrm{gel}}$.
* `Coagulation.kernelInf_le_effectiveRate`, `Coagulation.effectiveRate_le_kernelSup`,
  `Coagulation.inv_kernelSup_le_gelationTime`, `Coagulation.gelationTime_le_inv_kernelInf`,
  `Coagulation.inv_globalMoment_two_zero_le_gelationTime_of_kernelSup_le_one`,
  `Coagulation.inv_bound_mul_le_gelationTime`, `Coagulation.gelationTime_bounds_eq_iff`:
  general kernel bounds on $t_{\mathrm{gel}}$ and the constant-kernel equality criterion.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Coagulation

/-! ### Section 3: Triangular Recursive Linear ODE, Integral Formula, and Uniqueness -/

section RecursiveUniqueness

variable {S : Type*}

/-- Local depletion rate $p(x) = \sum_{y \in S} G(x, y)\, m_1(y, 0)$ associated with an initial
cluster distribution. -/
noncomputable def localDepletionRate (G : S → S → ℝ) (lam : ℝ → ℕ+ → S → ℝ) (x : S) : ℝ :=
  ∑' y : S, G x y * localMoment lam 1 y 0

/-- Definition unfolding for `Coagulation.localDepletionRate`. -/
theorem localDepletionRate_def (G : S → S → ℝ) (lam : ℝ → ℕ+ → S → ℝ) (x : S) :
    localDepletionRate G lam x = ∑' y : S, G x y * localMoment lam 1 y 0 := rfl

lemma localDepletionRate_nonneg {G : S → S → ℝ} (hG : ∀ x y, 0 ≤ G x y)
    {lam : ℝ → ℕ+ → S → ℝ} (hlam0 : ∀ j y, 0 ≤ lam 0 j y) (x : S) :
    0 ≤ localDepletionRate G lam x :=
  tsum_nonneg fun y ↦ mul_nonneg (hG x y) (localMoment_nonneg fun j ↦ hlam0 j y)

lemma localDepletionRate_le {G : S → S → ℝ} {B : ℝ} (hG : IsBoundedNonnegKernel G B)
    {lam : ℝ → ℕ+ → S → ℝ} (hlam0 : ∀ j y, 0 ≤ lam 0 j y) (hIC1 : globalMomentENN lam 1 0 < ⊤)
    (x : S) :
    localDepletionRate G lam x ≤ B * globalMoment lam 1 0 := by
  have h1 := ((globalMomentENN_lt_top_iff hlam0).1 hIC1).2
  have hsum : Summable fun y : S ↦ G x y * localMoment lam 1 y 0 :=
    Summable.of_nonneg_of_le (fun y ↦ mul_nonneg (hG.nonneg x y)
      (localMoment_nonneg fun j ↦ hlam0 j y))
      (fun y ↦ mul_le_mul_of_nonneg_right (hG.le x y) (localMoment_nonneg fun j ↦ hlam0 j y))
      (h1.mul_left B)
  have hle := hsum.tsum_le_tsum (fun y ↦ mul_le_mul_of_nonneg_right (hG.le x y)
    (localMoment_nonneg fun j ↦ hlam0 j y)) (h1.mul_left B)
  rwa [h1.tsum_mul_left B, ← globalMoment_def] at hle

/-- Triangular coagulation source term $g_k(x, t) = \frac{1}{k} \sum_{y \in S} G(x, y)
\sum_{j = 1}^{k - 1} j^2 (k - j)\, \lambda_t(j, x)\, \lambda_t(k - j, y)$. -/
noncomputable def triangularSource (G : S → S → ℝ) (lam : ℝ → ℕ+ → S → ℝ)
    (t : ℝ) (k : ℕ+) (x : S) : ℝ :=
  (1 / ((k : ℕ) : ℝ)) * ∑' y : S, G x y *
    ∑ j ∈ Finset.Ico (1 : ℕ+) k,
      ((j : ℕ) : ℝ) ^ 2 * (((k - j : ℕ+) : ℕ) : ℝ) * lam t j x * lam t (k - j) y

/-- Definition unfolding for `Coagulation.triangularSource`. -/
theorem triangularSource_def (G : S → S → ℝ) (lam : ℝ → ℕ+ → S → ℝ)
    (t : ℝ) (k : ℕ+) (x : S) :
    triangularSource G lam t k x =
      (1 / ((k : ℕ) : ℝ)) * ∑' y : S, G x y *
        ∑ j ∈ Finset.Ico (1 : ℕ+) k,
          ((j : ℕ) : ℝ) ^ 2 * (((k - j : ℕ+) : ℕ) : ℝ) * lam t j x * lam t (k - j) y := rfl

@[simp]
lemma triangularSource_one (G : S → S → ℝ) (lam : ℝ → ℕ+ → S → ℝ) (t : ℝ) (x : S) :
    triangularSource G lam t 1 x = 0 := by
  simp [triangularSource_def]

lemma triangularSource_eq_spatialCoagGain {G : S → S → ℝ} {lam : ℝ → ℕ+ → S → ℝ} {T₁ : ℝ}
    (hsol : IsSpatialCoagSol G lam T₁) {t : ℝ} (ht : t ∈ Ico 0 T₁) (k : ℕ+) (x : S) :
    triangularSource G lam t k x = spatialCoagGain G lam t k x := by
  have hsum : Summable fun y : S ↦ G x y * ∑ j ∈ Finset.Ico (1 : ℕ+) k,
      ((j : ℕ) : ℝ) ^ 2 * (((k - j : ℕ+) : ℕ) : ℝ) * lam t j x * lam t (k - j) y := by
    refine ((hsol.2.1 t ht k x).mul_left ((k : ℕ) : ℝ)).congr fun y ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hk0 : ((k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k.ne_zero
    field_simp
  rw [triangularSource_def, spatialCoagGain_def, ← hsum.tsum_mul_left (1 / ((k : ℕ) : ℝ))]
  refine tsum_congr fun y ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **Triangular linear ODE** (`thm:coag-spatial-recursive` (i), ODE part): under condition (A1),
$\frac{d}{dt}\lambda_t(k, x) = g_k(x, t) - k p(x) \lambda_t(k, x)$ on $[0, T_1)$. -/
theorem hasDerivWithinAt_add_mul_localDepletionRate {G : S → S → ℝ} {B : ℝ}
    {lam : ℝ → ℕ+ → S → ℝ} {T₁ : ℝ}
    (hsol : IsSpatialCoagSol G lam T₁) (hG : IsBoundedNonnegKernel G B)
    (hIC1 : globalMomentENN lam 1 0 < ⊤) (hA1 : HasUniformFirstMomentControl G lam T₁)
    {t : ℝ} (ht : t ∈ Ico 0 T₁) (k : ℕ+) (x : S) :
    HasDerivWithinAt (fun s ↦ lam s k x)
      (triangularSource G lam t k x - ((k : ℕ) : ℝ) * localDepletionRate G lam x * lam t k x)
      (Ico 0 T₁) t := by
  have hp : (∑' y : S, ∑' j : ℕ+, ((j : ℕ) : ℝ) * G x y * lam t j y) =
      localDepletionRate G lam x := by
    rw [localDepletionRate_def]
    refine tsum_congr fun y ↦ ?_
    have hm1 := (localMomentENN_lt_top_iff (fun j ↦ hsol.1 t ht j y)).1 (hA1.1 t ht y).1
    have hm1' : Summable fun j : ℕ+ ↦ ((j : ℕ) : ℝ) * lam t j y := by
      simpa only [pow_one] using hm1
    rw [← localMoment_one_eq_init hsol hG hIC1 hA1 ht y, localMoment_def]
    simp_rw [pow_one, ← hm1'.tsum_mul_left (G x y)]
    exact tsum_congr fun j ↦ by ring
  refine (hsol.2.2.2.2 t ht k x).congr_deriv ?_
  rw [spatialCoagRHS_def, triangularSource_eq_spatialCoagGain hsol ht k x, spatialCoagLoss_def, hp]
  ring

private lemma continuousOn_finset_sum {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} {t : Set α}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun a ↦ ∑ i ∈ s, f i a) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert i s hi ih =>
    have hadd : ContinuousOn (fun a ↦ f i a + ∑ j ∈ s, f j a) t :=
      (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    simpa [Finset.sum_insert hi] using hadd

lemma continuousOn_lam {G : S → S → ℝ} {lam : ℝ → ℕ+ → S → ℝ} {T₁ : ℝ}
    (hsol : IsSpatialCoagSol G lam T₁) (k : ℕ+) (x : S) :
    ContinuousOn (fun s ↦ lam s k x) (Ico 0 T₁) := fun t ht ↦
  (hsol.2.2.2.2 t ht k x).continuousWithinAt

lemma continuousOn_triangularSource {G : S → S → ℝ} {B : ℝ}
    {lam : ℝ → ℕ+ → S → ℝ} {T₁ : ℝ}
    (hsol : IsSpatialCoagSol G lam T₁) (hG : IsBoundedNonnegKernel G B)
    (hIC1 : globalMomentENN lam 1 0 < ⊤) (hA1 : HasUniformFirstMomentControl G lam T₁)
    (k : ℕ+) (x : S) :
    ContinuousOn (fun s ↦ triangularSource G lam s k x) (Ico 0 T₁) := by
  by_cases hT₁ : 0 < T₁
  · have hIC_loc : ∀ y, localMomentENN lam 1 y 0 < ⊤ :=
      fun y ↦ ENNReal.lt_top_of_tsum_ne_top hIC1.ne y
    have hIC_sum : Summable fun y : S ↦ localMoment lam 1 y 0 :=
      ((globalMomentENN_lt_top_iff (fun i y ↦ hsol.1 0 ⟨le_rfl, hT₁⟩ i y)).1 hIC1).2
    have hB0 : 0 ≤ B := (hG.nonneg x x).trans (hG.le x x)
    refine ContinuousOn.mul continuousOn_const ?_
    refine continuousOn_tsum (u := fun y ↦
        B * ((k : ℕ) : ℝ) ^ 4 * localMoment lam 1 x 0 * localMoment lam 1 y 0)
      (fun y ↦ ContinuousOn.mul continuousOn_const (continuousOn_finset_sum _ fun j _ ↦
        ((continuousOn_lam hsol j x).const_mul _).mul (continuousOn_lam hsol (k - j) y)))
      (hIC_sum.mul_left _) fun y s hs ↦ ?_
    have hm1x : localMoment lam 1 x s = localMoment lam 1 x 0 :=
      localMoment_one_eq_init hsol hG hIC1 hA1 hs x
    have hm1y : localMoment lam 1 y s = localMoment lam 1 y 0 :=
      localMoment_one_eq_init hsol hG hIC1 hA1 hs y
    have hterm_nn : 0 ≤ G x y * ∑ j ∈ Finset.Ico (1 : ℕ+) k,
        ((j : ℕ) : ℝ) ^ 2 * (((k - j : ℕ+) : ℕ) : ℝ) * lam s j x * lam s (k - j) y :=
      mul_nonneg (hG.nonneg x y) (Finset.sum_nonneg fun j _ ↦
        mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity)) (hsol.1 s hs j x))
          (hsol.1 s hs (k - j) y))
    rw [Real.norm_of_nonneg hterm_nn]
    have hsum_le : (∑ j ∈ Finset.Ico (1 : ℕ+) k,
        ((j : ℕ) : ℝ) ^ 2 * (((k - j : ℕ+) : ℕ) : ℝ) * lam s j x * lam s (k - j) y) ≤
        ((k : ℕ) : ℝ) ^ 4 * localMoment lam 1 x 0 * localMoment lam 1 y 0 := by
      have hm1x_sum := (localMomentENN_lt_top_iff (fun i ↦ hsol.1 s hs i x)).1 (hA1.1 s hs x).1
      have hm1y_sum := (localMomentENN_lt_top_iff (fun i ↦ hsol.1 s hs i y)).1 (hA1.1 s hs y).1
      have hterm_le (j : ℕ+) (hj : j ∈ Finset.Ico (1 : ℕ+) k) :
          ((j : ℕ) : ℝ) ^ 2 * (((k - j : ℕ+) : ℕ) : ℝ) * lam s j x * lam s (k - j) y ≤
            ((k : ℕ) : ℝ) ^ 3 * localMoment lam 1 x 0 * localMoment lam 1 y 0 := by
        rw [Finset.mem_Ico] at hj
        have hjk : ((j : ℕ) : ℝ) ≤ ((k : ℕ) : ℝ) := Nat.cast_le.2 hj.2.le
        have hkj_nat : ((k - j : ℕ+) : ℕ) ≤ (k : ℕ) := by
          have hadd : (j : ℕ) + ((k - j : ℕ+) : ℕ) = (k : ℕ) :=
            congrArg PNat.val (PNat.add_sub_of_lt hj.2)
          omega
        have hkj : (((k - j : ℕ+) : ℕ) : ℝ) ≤ ((k : ℕ) : ℝ) := Nat.cast_le.2 hkj_nat
        have hlx : lam s j x ≤ localMoment lam 1 x 0 := by
          rw [← hm1x, localMoment_def]
          have h1 : lam s j x ≤ ((j : ℕ) : ℝ) ^ 1 * lam s j x := by
            have hj1 : (1 : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.one_le_cast.2 j.pos
            nlinarith [hsol.1 s hs j x]
          exact h1.trans (hm1x_sum.le_tsum j fun i _ ↦
            mul_nonneg (by positivity) (hsol.1 s hs i x))
        have hly : lam s (k - j) y ≤ localMoment lam 1 y 0 := by
          rw [← hm1y, localMoment_def]
          have h1 : lam s (k - j) y ≤ (((k - j : ℕ+) : ℕ) : ℝ) ^ 1 * lam s (k - j) y := by
            have h1' : (1 : ℝ) ≤ (((k - j : ℕ+) : ℕ) : ℝ) := Nat.one_le_cast.2 (k - j).pos
            nlinarith [hsol.1 s hs (k - j) y]
          exact h1.trans (hm1y_sum.le_tsum (k - j) fun i _ ↦
            mul_nonneg (by positivity) (hsol.1 s hs i y))
        have hmx0 : 0 ≤ localMoment lam 1 x 0 :=
          localMoment_nonneg fun i ↦ hsol.1 0 ⟨le_rfl, hT₁⟩ i x
        have hmy0 : 0 ≤ localMoment lam 1 y 0 :=
          localMoment_nonneg fun i ↦ hsol.1 0 ⟨le_rfl, hT₁⟩ i y
        have hcoeff : ((j : ℕ) : ℝ) ^ 2 * (((k - j : ℕ+) : ℕ) : ℝ) ≤ ((k : ℕ) : ℝ) ^ 3 := by
          calc ((j : ℕ) : ℝ) ^ 2 * (((k - j : ℕ+) : ℕ) : ℝ)
              ≤ ((k : ℕ) : ℝ) ^ 2 * ((k : ℕ) : ℝ) := by gcongr
            _ = ((k : ℕ) : ℝ) ^ 3 := by ring
        have hpart1 : ((j : ℕ) : ℝ) ^ 2 * (((k - j : ℕ+) : ℕ) : ℝ) * lam s j x ≤
            ((k : ℕ) : ℝ) ^ 3 * localMoment lam 1 x 0 :=
          mul_le_mul hcoeff hlx (hsol.1 s hs j x) (by positivity)
        exact mul_le_mul hpart1 hly (hsol.1 s hs (k - j) y) (mul_nonneg (by positivity) hmx0)
      have hcard : ((Finset.Ico (1 : ℕ+) k).card : ℝ) ≤ ((k : ℕ) : ℝ) := by
        classical
        have hc : (Finset.Ico (1 : ℕ+) k).card ≤ (k : ℕ) := by
          calc (Finset.Ico (1 : ℕ+) k).card
              = ((Finset.Ico (1 : ℕ+) k).image PNat.val).card :=
                (Finset.card_image_of_injective _ PNat.coe_injective).symm
            _ ≤ (Finset.Icc 1 (k : ℕ)).card := Finset.card_le_card fun n hn ↦ by
                rcases Finset.mem_image.1 hn with ⟨j, hj, rfl⟩
                rw [Finset.mem_Ico] at hj
                exact Finset.mem_Icc.2 ⟨j.pos, hj.2.le⟩
            _ = (k : ℕ) := by simp
        exact Nat.cast_le.2 hc
      calc (∑ j ∈ Finset.Ico (1 : ℕ+) k,
              ((j : ℕ) : ℝ) ^ 2 * (((k - j : ℕ+) : ℕ) : ℝ) * lam s j x * lam s (k - j) y)
          ≤ ∑ _j ∈ Finset.Ico (1 : ℕ+) k,
              ((k : ℕ) : ℝ) ^ 3 * localMoment lam 1 x 0 * localMoment lam 1 y 0 :=
            Finset.sum_le_sum hterm_le
        _ = ((Finset.Ico (1 : ℕ+) k).card : ℝ) *
              (((k : ℕ) : ℝ) ^ 3 * localMoment lam 1 x 0 * localMoment lam 1 y 0) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((k : ℕ) : ℝ) *
              (((k : ℕ) : ℝ) ^ 3 * localMoment lam 1 x 0 * localMoment lam 1 y 0) := by
            gcongr
            have hmx0 : 0 ≤ localMoment lam 1 x 0 :=
              localMoment_nonneg fun i ↦ hsol.1 0 ⟨le_rfl, hT₁⟩ i x
            have hmy0 : 0 ≤ localMoment lam 1 y 0 :=
              localMoment_nonneg fun i ↦ hsol.1 0 ⟨le_rfl, hT₁⟩ i y
            positivity
        _ = ((k : ℕ) : ℝ) ^ 4 * localMoment lam 1 x 0 * localMoment lam 1 y 0 := by ring
    calc G x y * (∑ j ∈ Finset.Ico (1 : ℕ+) k,
            ((j : ℕ) : ℝ) ^ 2 * (((k - j : ℕ+) : ℕ) : ℝ) * lam s j x * lam s (k - j) y)
        ≤ B * (((k : ℕ) : ℝ) ^ 4 * localMoment lam 1 x 0 * localMoment lam 1 y 0) :=
          mul_le_mul (hG.le x y) hsum_le (Finset.sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg
            (mul_nonneg (by positivity) (by positivity)) (hsol.1 s hs j x))
            (hsol.1 s hs (k - j) y)) hB0
      _ = B * ((k : ℕ) : ℝ) ^ 4 * localMoment lam 1 x 0 * localMoment lam 1 y 0 := by ring
  · rw [Ico_eq_empty hT₁]
    exact continuousOn_empty _

/-- **Explicit recursive integral representation** (`thm:coag-spatial-recursive` (i)): under
condition (A1),
$\lambda_t(k, x) = e^{-k t p(x)}\bigl(\lambda_0(k, x) + \int_0^t e^{k s p(x)} g_k(x, s)\,ds\bigr)$
for all $t \in [0, T_1)$, $k \ge 1$, and $x \in S$. -/
theorem eq_exp_neg_mul_integral_triangularSource {G : S → S → ℝ} {B : ℝ}
    {lam : ℝ → ℕ+ → S → ℝ} {T₁ : ℝ}
    (hsol : IsSpatialCoagSol G lam T₁) (hG : IsBoundedNonnegKernel G B)
    (hIC1 : globalMomentENN lam 1 0 < ⊤) (hA1 : HasUniformFirstMomentControl G lam T₁)
    {t : ℝ} (ht : t ∈ Ico 0 T₁) (k : ℕ+) (x : S) :
    lam t k x =
      Real.exp (-((k : ℕ) : ℝ) * t * localDepletionRate G lam x) *
        (lam 0 k x + ∫ s in 0..t,
          Real.exp (((k : ℕ) : ℝ) * s * localDepletionRate G lam x) *
            triangularSource G lam s k x) := by
  let p := localDepletionRate G lam x
  let F : ℝ → ℝ := fun s ↦ Real.exp (((k : ℕ) : ℝ) * s * p) * lam s k x
  have hsub : Icc 0 t ⊆ Ico 0 T₁ := Icc_subset_Ico_right ht.2
  have hcont_exp : Continuous (fun s ↦ Real.exp (((k : ℕ) : ℝ) * s * p)) :=
    Real.continuous_exp.comp ((continuous_const.mul continuous_id).mul continuous_const)
  have hcont_F : ContinuousOn F (Icc 0 t) :=
    hcont_exp.continuousOn.mul ((continuousOn_lam hsol k x).mono hsub)
  have hderiv_F : ∀ s ∈ Ioo 0 t,
      HasDerivWithinAt F (Real.exp (((k : ℕ) : ℝ) * s * p) * triangularSource G lam s k x)
        (Ioi s) s := by
    intro s hs
    have hs' : s ∈ Ico 0 T₁ := ⟨hs.1.le, hs.2.trans ht.2⟩
    have hexp : HasDerivAt (fun u ↦ Real.exp (((k : ℕ) : ℝ) * u * p))
        (Real.exp (((k : ℕ) : ℝ) * s * p) * (((k : ℕ) : ℝ) * p)) s := by
      have hlin : HasDerivAt (fun u ↦ ((k : ℕ) : ℝ) * u * p) (((k : ℕ) : ℝ) * p) s := by
        simpa using ((hasDerivAt_id s).const_mul ((k : ℕ) : ℝ)).mul_const p
      simpa using hlin.exp
    have hlam := (hasDerivWithinAt_add_mul_localDepletionRate hsol hG hIC1 hA1 hs' k x).mono hsub
    have hd_within : HasDerivWithinAt F
        (Real.exp (((k : ℕ) : ℝ) * s * p) * triangularSource G lam s k x) (Icc 0 t) s := by
      refine (hexp.hasDerivWithinAt.mul hlam).congr_deriv ?_
      change (Real.exp (((k : ℕ) : ℝ) * s * p) * (((k : ℕ) : ℝ) * p)) * lam s k x +
          Real.exp (((k : ℕ) : ℝ) * s * p) *
            (triangularSource G lam s k x - ((k : ℕ) : ℝ) * p * lam s k x) =
        Real.exp (((k : ℕ) : ℝ) * s * p) * triangularSource G lam s k x
      ring
    exact (hd_within.hasDerivAt (Icc_mem_nhds hs.1 hs.2)).hasDerivWithinAt
  have hint : IntervalIntegrable
      (fun s ↦ Real.exp (((k : ℕ) : ℝ) * s * p) * triangularSource G lam s k x) volume 0 t :=
    (hcont_exp.continuousOn.mul
      ((continuousOn_triangularSource hsol hG hIC1 hA1 k x).mono hsub)).intervalIntegrable_of_Icc
      ht.1
  have heq := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1 hcont_F hderiv_F hint
  have hF0 : F 0 = lam 0 k x := by simp [F]
  have hsum_F : lam 0 k x + (F t - F 0) = F t := by linarith [hF0]
  rw [heq, hsum_F]
  dsimp [F]
  rw [← mul_assoc, ← Real.exp_add,
    show -((k : ℕ) : ℝ) * t * localDepletionRate G lam x + ((k : ℕ) : ℝ) * t * p = 0 by
      dsimp [p]; ring,
    Real.exp_zero, one_mul]

/-- Closed-form exponential decay for monomers ($k = 1$) under condition (A1). -/
theorem eq_exp_neg_mul_init_one {G : S → S → ℝ} {B : ℝ}
    {lam : ℝ → ℕ+ → S → ℝ} {T₁ : ℝ}
    (hsol : IsSpatialCoagSol G lam T₁) (hG : IsBoundedNonnegKernel G B)
    (hIC1 : globalMomentENN lam 1 0 < ⊤) (hA1 : HasUniformFirstMomentControl G lam T₁)
    {t : ℝ} (ht : t ∈ Ico 0 T₁) (x : S) :
    lam t 1 x = lam 0 1 x * Real.exp (-(t * localDepletionRate G lam x)) := by
  have h := eq_exp_neg_mul_integral_triangularSource hsol hG hIC1 hA1 ht 1 x
  simp only [PNat.val_ofNat, Nat.cast_one, neg_mul, one_mul, triangularSource_one, mul_zero,
    intervalIntegral.integral_zero, add_zero] at h
  rw [h, mul_comm]

/-- **Uniqueness under first-moment control** (`thm:coag-spatial-recursive` (ii)): any two
spatial solutions on $[0, T_1)$ with identical initial data satisfying condition (A1) coincide
identically on $[0, T_1) \times \mathbb{N}_+ \times S$. -/
theorem eqOn_of_isSpatialCoagSol_eqOn_zero {G : S → S → ℝ} {B : ℝ}
    {lam₁ lam₂ : ℝ → ℕ+ → S → ℝ} {T₁ : ℝ}
    (hsol₁ : IsSpatialCoagSol G lam₁ T₁) (hsol₂ : IsSpatialCoagSol G lam₂ T₁)
    (hG : IsBoundedNonnegKernel G B)
    (hIC1 : globalMomentENN lam₁ 1 0 < ⊤)
    (hA1₁ : HasUniformFirstMomentControl G lam₁ T₁)
    (hA1₂ : HasUniformFirstMomentControl G lam₂ T₁)
    (h0 : ∀ k x, lam₁ 0 k x = lam₂ 0 k x) :
    ∀ t ∈ Ico 0 T₁, ∀ k x, lam₁ t k x = lam₂ t k x := by
  have hIC2 : globalMomentENN lam₂ 1 0 < ⊤ := by
    simpa only [globalMomentENN_def, localMomentENN_def, h0] using hIC1
  have hp_eq (x : S) : localDepletionRate G lam₁ x = localDepletionRate G lam₂ x := by
    simp [localDepletionRate_def, localMoment_def, h0]
  suffices H : ∀ n : ℕ, ∀ k : ℕ+, (k : ℕ) = n → ∀ t ∈ Ico 0 T₁, ∀ x, lam₁ t k x = lam₂ t k x from
    fun t ht k x ↦ H (k : ℕ) k rfl t ht x
  intro n
  refine Nat.strong_induction_on n fun n ih k hk t ht x ↦ ?_
  rw [eq_exp_neg_mul_integral_triangularSource hsol₁ hG hIC1 hA1₁ ht k x,
    eq_exp_neg_mul_integral_triangularSource hsol₂ hG hIC2 hA1₂ ht k x, hp_eq x, h0 k x]
  congr 2
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht.1] at hs
  have hs' : s ∈ Ico 0 T₁ := ⟨hs.1, hs.2.trans_lt ht.2⟩
  congr 1
  simp only [triangularSource_def]
  congr 1
  refine tsum_congr fun y ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Ico] at hj
  have hj_lt : (j : ℕ) < n := hk ▸ (PNat.coe_lt_coe j k).2 hj.2
  have hkj_lt : ((k - j : ℕ+) : ℕ) < n := by
    have hadd : (j : ℕ) + ((k - j : ℕ+) : ℕ) = (k : ℕ) := by
      have := congrArg PNat.val (PNat.add_sub_of_lt hj.2)
      exact this
    have hjpos : 0 < (j : ℕ) := j.pos
    omega
  rw [ih (j : ℕ) hj_lt j rfl s hs' x, ih ((k - j : ℕ+) : ℕ) hkj_lt (k - j) rfl s hs' y]

/-- Uniqueness on the full pre-gelation interval $[0, t_{\mathrm{gel}})$ whenever both
solutions satisfy (A1) on every $[0, T_1) \subset [0, t_{\mathrm{gel}})$. -/
theorem eqOn_of_isSpatialCoagSol_lt_gelationTime {G : S → S → ℝ} {B : ℝ}
    {lam₁ lam₂ : ℝ → ℕ+ → S → ℝ}
    (hsol₁ : ∀ T₁ : ℝ, 0 < T₁ → ENNReal.ofReal T₁ < gelationTime lam₁ →
      IsSpatialCoagSol G lam₁ T₁)
    (hsol₂ : ∀ T₁ : ℝ, 0 < T₁ → ENNReal.ofReal T₁ < gelationTime lam₁ →
      IsSpatialCoagSol G lam₂ T₁)
    (hG : IsBoundedNonnegKernel G B)
    (hIC1 : globalMomentENN lam₁ 1 0 < ⊤)
    (hA1₁ : ∀ T₁ : ℝ, 0 < T₁ → ENNReal.ofReal T₁ < gelationTime lam₁ →
      HasUniformFirstMomentControl G lam₁ T₁)
    (hA1₂ : ∀ T₁ : ℝ, 0 < T₁ → ENNReal.ofReal T₁ < gelationTime lam₁ →
      HasUniformFirstMomentControl G lam₂ T₁)
    (h0 : ∀ k x, lam₁ 0 k x = lam₂ 0 k x)
    {t : ℝ} (ht0 : 0 ≤ t) (ht_gel : ENNReal.ofReal t < gelationTime lam₁) (k : ℕ+) (x : S) :
    lam₁ t k x = lam₂ t k x := by
  obtain ⟨T₁, hT₁_lt, hT₁_fin⟩ := (lt_gelationTime_iff ht0).1 ht_gel
  have hT₁_pos : 0 < T₁ := ht0.trans_lt hT₁_lt
  have hT₂_pos : 0 < (t + T₁) / 2 := by linarith
  have hT₂_lt_T₁ : (t + T₁) / 2 < T₁ := by linarith
  have hT₂_gel : ENNReal.ofReal ((t + T₁) / 2) < gelationTime lam₁ :=
    lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hT₁_pos).2 hT₂_lt_T₁)
      (ofReal_le_gelationTime hT₁_pos hT₁_fin)
  exact eqOn_of_isSpatialCoagSol_eqOn_zero (hsol₁ _ hT₂_pos hT₂_gel) (hsol₂ _ hT₂_pos hT₂_gel)
    hG hIC1 (hA1₁ _ hT₂_pos hT₂_gel) (hA1₂ _ hT₂_pos hT₂_gel) h0 t
    ⟨ht0, by linarith⟩ k x

end RecursiveUniqueness

/-! ### Section 4: Riccati Equation and Exact Gelation-Time Characterization -/

section RiccatiGelation

variable {S : Type*}

/-- Normalized second-moment spatial profile $p_t(x) = m_2(x, t) / M_2(t)$ on $S$. -/
noncomputable def normSecondMoment (lam : ℝ → ℕ+ → S → ℝ) (t : ℝ) (x : S) : ℝ :=
  localMoment lam 2 x t / globalMoment lam 2 t

/-- Definition unfolding for `Coagulation.normSecondMoment`. -/
theorem normSecondMoment_def (lam : ℝ → ℕ+ → S → ℝ) (t : ℝ) (x : S) :
    normSecondMoment lam t x = localMoment lam 2 x t / globalMoment lam 2 t := rfl

lemma normSecondMoment_nonneg {lam : ℝ → ℕ+ → S → ℝ} {t : ℝ}
    (hnn : ∀ i x, 0 ≤ lam t i x) (x : S) : 0 ≤ normSecondMoment lam t x :=
  div_nonneg (localMoment_nonneg fun i ↦ hnn i x) (globalMoment_nonneg hnn)

lemma summable_normSecondMoment {lam : ℝ → ℕ+ → S → ℝ} {t : ℝ}
    (hnn : ∀ i x, 0 ≤ lam t i x) (hM2 : globalMomentENN lam 2 t < ⊤) :
    Summable (normSecondMoment lam t) :=
  (((globalMomentENN_lt_top_iff hnn).1 hM2).2).div_const (globalMoment lam 2 t)

lemma tsum_normSecondMoment_eq_one {lam : ℝ → ℕ+ → S → ℝ} {t : ℝ}
    (hpos : 0 < globalMoment lam 2 t) :
    ∑' x : S, normSecondMoment lam t x = 1 := by
  simp only [normSecondMoment_def]
  rw [tsum_div_const, ← globalMoment_def, div_self hpos.ne']

/-- Effective spatial interaction rate $\alpha(t) = \sum_{x, y \in S} G(x, y)\, p_t(x)\, p_t(y)$. -/
noncomputable def effectiveRate (G : S → S → ℝ) (lam : ℝ → ℕ+ → S → ℝ) (t : ℝ) : ℝ :=
  ∑' x : S, ∑' y : S, G x y * normSecondMoment lam t x * normSecondMoment lam t y

/-- Definition unfolding for `Coagulation.effectiveRate`. -/
theorem effectiveRate_def (G : S → S → ℝ) (lam : ℝ → ℕ+ → S → ℝ) (t : ℝ) :
    effectiveRate G lam t =
      ∑' x : S, ∑' y : S, G x y * normSecondMoment lam t x * normSecondMoment lam t y := rfl

lemma effectiveRate_nonneg {G : S → S → ℝ} (hG : ∀ x y, 0 ≤ G x y)
    {lam : ℝ → ℕ+ → S → ℝ} {t : ℝ} (hnn : ∀ i x, 0 ≤ lam t i x) :
    0 ≤ effectiveRate G lam t :=
  tsum_nonneg fun x ↦ tsum_nonneg fun y ↦
    mul_nonneg (mul_nonneg (hG x y) (normSecondMoment_nonneg hnn x))
      (normSecondMoment_nonneg hnn y)

lemma effectiveRate_le_bound {G : S → S → ℝ} {B : ℝ} (hG : IsBoundedNonnegKernel G B)
    {lam : ℝ → ℕ+ → S → ℝ} {t : ℝ} (hnn : ∀ i x, 0 ≤ lam t i x)
    (hM2 : globalMomentENN lam 2 t < ⊤) (hpos : 0 < globalMoment lam 2 t) :
    effectiveRate G lam t ≤ B := by
  have hp_sum := summable_normSecondMoment hnn hM2
  have hp_one := tsum_normSecondMoment_eq_one hpos
  have hy_sum (x : S) :
      Summable fun y : S ↦ G x y * normSecondMoment lam t x * normSecondMoment lam t y :=
    Summable.of_nonneg_of_le
      (fun y ↦ mul_nonneg (mul_nonneg (hG.nonneg x y) (normSecondMoment_nonneg hnn x))
        (normSecondMoment_nonneg hnn y))
      (fun y ↦ mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hG.le x y)
        (normSecondMoment_nonneg hnn x)) (normSecondMoment_nonneg hnn y))
      (hp_sum.mul_left (B * normSecondMoment lam t x))
  have hx_le (x : S) :
      (∑' y : S, G x y * normSecondMoment lam t x * normSecondMoment lam t y) ≤
        B * normSecondMoment lam t x := by
    have h := (hy_sum x).tsum_le_tsum (fun y ↦ mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hG.le x y) (normSecondMoment_nonneg hnn x))
      (normSecondMoment_nonneg hnn y)) (hp_sum.mul_left (B * normSecondMoment lam t x))
    rwa [hp_sum.tsum_mul_left, hp_one, mul_one] at h
  have hx_sum : Summable fun x : S ↦
      ∑' y : S, G x y * normSecondMoment lam t x * normSecondMoment lam t y :=
    Summable.of_nonneg_of_le (fun x ↦ tsum_nonneg fun y ↦ mul_nonneg (mul_nonneg (hG.nonneg x y)
      (normSecondMoment_nonneg hnn x)) (normSecondMoment_nonneg hnn y)) hx_le (hp_sum.mul_left B)
  have h := hx_sum.tsum_le_tsum hx_le (hp_sum.mul_left B)
  rwa [hp_sum.tsum_mul_left B, hp_one, mul_one] at h

lemma effectiveRate_mul_sq_eq {G : S → S → ℝ} {B : ℝ} (hG : IsBoundedNonnegKernel G B)
    {lam : ℝ → ℕ+ → S → ℝ} {t : ℝ} (hnn : ∀ i x, 0 ≤ lam t i x)
    (hM2 : globalMomentENN lam 2 t < ⊤) (hpos : 0 < globalMoment lam 2 t) :
    effectiveRate G lam t * (globalMoment lam 2 t) ^ 2 =
      ∑' x : S, ∑' y : S, G x y * localMoment lam 2 x t * localMoment lam 2 y t := by
  have hm_sum := ((globalMomentENN_lt_top_iff hnn).1 hM2).2
  have hp_sum := summable_normSecondMoment hnn hM2
  have hy_sum (x : S) :
      Summable fun y : S ↦ G x y * normSecondMoment lam t x * normSecondMoment lam t y :=
    Summable.of_nonneg_of_le
      (fun y ↦ mul_nonneg (mul_nonneg (hG.nonneg x y) (normSecondMoment_nonneg hnn x))
        (normSecondMoment_nonneg hnn y))
      (fun y ↦ mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hG.le x y)
        (normSecondMoment_nonneg hnn x)) (normSecondMoment_nonneg hnn y))
      (hp_sum.mul_left (B * normSecondMoment lam t x))
  have hx_sum : Summable fun x : S ↦
      ∑' y : S, G x y * normSecondMoment lam t x * normSecondMoment lam t y :=
    Summable.of_nonneg_of_le (fun x ↦ tsum_nonneg fun y ↦ mul_nonneg (mul_nonneg (hG.nonneg x y)
      (normSecondMoment_nonneg hnn x)) (normSecondMoment_nonneg hnn y))
      (fun x ↦ by
        have h := (hy_sum x).tsum_le_tsum (fun y ↦ mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hG.le x y) (normSecondMoment_nonneg hnn x))
          (normSecondMoment_nonneg hnn y)) (hp_sum.mul_left (B * normSecondMoment lam t x))
        rwa [hp_sum.tsum_mul_left, tsum_normSecondMoment_eq_one hpos, mul_one] at h)
      (hp_sum.mul_left B)
  rw [effectiveRate_def, ← hx_sum.tsum_mul_right ((globalMoment lam 2 t) ^ 2)]
  refine tsum_congr fun x ↦ ?_
  rw [← (hy_sum x).tsum_mul_right ((globalMoment lam 2 t) ^ 2)]
  refine tsum_congr fun y ↦ ?_
  simp only [normSecondMoment_def]
  have hM0 : globalMoment lam 2 t ≠ 0 := hpos.ne'
  field_simp

/-- Continuity of the effective rate $\alpha$ on $[0, T_1)$ when $M_2(0) > 0$. -/
theorem continuousOn_effectiveRate {G : S → S → ℝ} {B : ℝ}
    {lam : ℝ → ℕ+ → S → ℝ} {T₁ : ℝ}
    (hsol : IsSpatialCoagSol G lam T₁) (hG : IsBoundedNonnegKernel G B)
    (hIC1 : globalMomentENN lam 1 0 < ⊤)
    (hA1 : HasUniformFirstMomentControl G lam T₁)
    (hA2 : HasUniformSecondMomentControl G lam T₁)
    (hSize : HasSizeSeriesUniformControl G lam T₁)
    (hM2_pos : 0 < globalMoment lam 2 0) :
    ContinuousOn (effectiveRate G lam) (Ico 0 T₁) := by
  by_cases hS : IsEmpty S
  · have hzero : effectiveRate G lam = fun _ ↦ 0 := by
      ext s
      simp [effectiveRate_def]
    rw [hzero]
    exact continuousOn_const
  · rw [not_isEmpty_iff] at hS
    have hB0 : 0 ≤ B := hG.nonneg_bound
    have hmono := monotoneOn_globalMoment_two hsol hG hIC1 hA1 hA2 hSize
    have hM2_pos_on : ∀ t ∈ Ico 0 T₁, 0 < globalMoment lam 2 t := fun t ht ↦
      hM2_pos.trans_le (hmono ⟨le_rfl, ht.1.trans_lt ht.2⟩ ht ht.1)
    have hcont_M2 := continuousOn_globalMoment_two hsol hG hIC1 hA1 hA2 hSize
    have hcont_num : ContinuousOn
        (fun t ↦ ∑' x : S, ∑' y : S, G x y * localMoment lam 2 x t * localMoment lam 2 y t)
        (Ico 0 T₁) := by
      intro t ht
      let T := (t + T₁) / 2
      have htT : t < T := by dsimp [T]; linarith [ht.2]
      have hT : T ∈ Ico 0 T₁ := ⟨ht.1.trans htT.le, by dsimp [T]; linarith [ht.2]⟩
      have hsub : Icc 0 T ⊆ Ico 0 T₁ := Icc_subset_Ico_right hT.2
      obtain ⟨C₂, hC₂⟩ := hA2.2.1 T hT
      have hC20 : 0 ≤ C₂ :=
        (globalMoment_nonneg fun i y ↦ hsol.1 0 ⟨le_rfl, ht.1.trans_lt ht.2⟩ i y).trans
          (hC₂ ⟨0, ⟨le_rfl, hT.1⟩, rfl⟩)
      have hcont_y (x : S) :
          ContinuousOn (fun s ↦ ∑' y : S, G x y * localMoment lam 2 y s) (Icc 0 T) := by
        refine (hSize.2.2.2.2.1 T hT x).tendstoUniformlyOn.continuousOn
          (Frequently.of_forall fun U ↦ continuousOn_finset_sum U fun y _ ↦
            continuousOn_const.mul
              ((continuousOn_localMoment_two hsol hG hIC1 hA1 hA2 hSize y).mono hsub))
      have hcont_term (x : S) :
          ContinuousOn (fun s ↦ ∑' y : S, G x y * localMoment lam 2 x s * localMoment lam 2 y s)
            (Icc 0 T) := by
        refine (((continuousOn_localMoment_two hsol hG hIC1 hA1 hA2 hSize x).mono hsub).mul
          (hcont_y x)).congr fun s hs ↦ ?_
        have hs' := hsub hs
        have hM2_sum := ((globalMomentENN_lt_top_iff (fun i y ↦ hsol.1 s hs' i y)).1
          (hA2.1 s hs')).2
        have hGm2 : Summable fun y : S ↦ G x y * localMoment lam 2 y s :=
          Summable.of_nonneg_of_le (fun y ↦ mul_nonneg (hG.nonneg x y)
            (localMoment_nonneg fun i ↦ hsol.1 s hs' i y))
            (fun y ↦ mul_le_mul_of_nonneg_right (hG.le x y)
              (localMoment_nonneg fun i ↦ hsol.1 s hs' i y)) (hM2_sum.mul_left B)
        change (∑' y : S, G x y * localMoment lam 2 x s * localMoment lam 2 y s) =
          localMoment lam 2 x s * ∑' y : S, G x y * localMoment lam 2 y s
        rw [← hGm2.tsum_mul_left (localMoment lam 2 x s)]
        exact tsum_congr fun y ↦ by ring
      have hunif_x : HasSumUniformlyOn
          (fun x s ↦ ∑' y : S, G x y * localMoment lam 2 x s * localMoment lam 2 y s)
          (fun s ↦ ∑' x : S, ∑' y : S, G x y * localMoment lam 2 x s * localMoment lam 2 y s)
          (Icc 0 T) := by
        refine hasSumUniformlyOn_of_nonneg_le (C := B * C₂) (mul_nonneg hB0 hC20)
          (fun x s hs ↦ tsum_nonneg fun y ↦ mul_nonneg (mul_nonneg (hG.nonneg x y)
            (localMoment_nonneg fun i ↦ hsol.1 s (hsub hs) i x))
            (localMoment_nonneg fun i ↦ hsol.1 s (hsub hs) i y))
          (fun x s hs ↦ ?_) (hSize.2.2.2.2.2 T hT)
        have hs' := hsub hs
        have hM2_sum := ((globalMomentENN_lt_top_iff (fun i y ↦ hsol.1 s hs' i y)).1
          (hA2.1 s hs')).2
        have hsum_y : Summable fun y : S ↦ G x y * localMoment lam 2 x s * localMoment lam 2 y s :=
          Summable.of_nonneg_of_le (fun y ↦ mul_nonneg (mul_nonneg (hG.nonneg x y)
            (localMoment_nonneg fun i ↦ hsol.1 s hs' i x))
            (localMoment_nonneg fun i ↦ hsol.1 s hs' i y))
            (fun y ↦ mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hG.le x y)
              (localMoment_nonneg fun i ↦ hsol.1 s hs' i x))
              (localMoment_nonneg fun i ↦ hsol.1 s hs' i y))
            (hM2_sum.mul_left (B * localMoment lam 2 x s))
        have h1 := hsum_y.tsum_le_tsum (fun y ↦ mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hG.le x y) (localMoment_nonneg fun i ↦ hsol.1 s hs' i x))
          (localMoment_nonneg fun i ↦ hsol.1 s hs' i y))
          (hM2_sum.mul_left (B * localMoment lam 2 x s))
        rw [hM2_sum.tsum_mul_left (B * localMoment lam 2 x s), ← globalMoment_def] at h1
        calc (∑' y : S, G x y * localMoment lam 2 x s * localMoment lam 2 y s)
            ≤ B * localMoment lam 2 x s * globalMoment lam 2 s := h1
          _ ≤ B * localMoment lam 2 x s * C₂ := by
              gcongr
              · exact mul_nonneg hB0 (localMoment_nonneg fun i ↦ hsol.1 s hs' i x)
              · exact hC₂ ⟨s, hs, rfl⟩
          _ = B * C₂ * localMoment lam 2 x s := by ring
      have hcont_Icc : ContinuousOn
          (fun s ↦ ∑' x : S, ∑' y : S, G x y * localMoment lam 2 x s * localMoment lam 2 y s)
          (Icc 0 T) :=
        hunif_x.tendstoUniformlyOn.continuousOn (Frequently.of_forall fun U ↦
          continuousOn_finset_sum U fun x _ ↦ hcont_term x)
      exact (hcont_Icc t ⟨ht.1, htT.le⟩).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (inter_mem_nhdsWithin (Ico 0 T₁) (Iio_mem_nhds htT))
          fun u hu ↦ ⟨hu.1.1, hu.2.le⟩)
    have hcont_div : ContinuousOn
        (fun s ↦ (∑' x : S, ∑' y : S, G x y * localMoment lam 2 x s * localMoment lam 2 y s) /
          (globalMoment lam 2 s) ^ 2) (Ico 0 T₁) :=
      hcont_num.div (hcont_M2.pow 2) fun s hs ↦ pow_ne_zero 2 (hM2_pos_on s hs).ne'
    refine hcont_div.congr fun s hs ↦ ?_
    have hmul := effectiveRate_mul_sq_eq hG (fun i x ↦ hsol.1 s hs i x) (hA2.1 s hs)
      (hM2_pos_on s hs)
    dsimp only
    rw [← hmul, mul_div_cancel_right₀ _ (pow_ne_zero 2 (hM2_pos_on s hs).ne')]

/-- **Riccati ODE** (`thm:coag-riccati-gelation` (i)): under (A1), (A2), uniform size/spatial
series control, and $M_2(0) > 0$, $\frac{d}{dt} M_2(t) = \alpha(t) M_2(t)^2$ on $[0, T_1)$. -/
theorem hasDerivWithinAt_globalMoment_two_eq_effectiveRate {G : S → S → ℝ} {B : ℝ}
    {lam : ℝ → ℕ+ → S → ℝ} {T₁ : ℝ}
    (hsol : IsSpatialCoagSol G lam T₁) (hG : IsBoundedNonnegKernel G B)
    (hIC1 : globalMomentENN lam 1 0 < ⊤)
    (hA1 : HasUniformFirstMomentControl G lam T₁)
    (hA2 : HasUniformSecondMomentControl G lam T₁)
    (hSize : HasSizeSeriesUniformControl G lam T₁)
    (hM2_pos : 0 < globalMoment lam 2 0) {t : ℝ} (ht : t ∈ Ico 0 T₁) :
    HasDerivWithinAt (globalMoment lam 2) (effectiveRate G lam t * (globalMoment lam 2 t) ^ 2)
      (Ico 0 T₁) t := by
  have hmono := monotoneOn_globalMoment_two hsol hG hIC1 hA1 hA2 hSize
  have ht_pos : 0 < globalMoment lam 2 t :=
    hM2_pos.trans_le (hmono ⟨le_rfl, ht.1.trans_lt ht.2⟩ ht ht.1)
  rw [effectiveRate_mul_sq_eq hG (fun i x ↦ hsol.1 t ht i x) (hA2.1 t ht) ht_pos]
  exact hasDerivWithinAt_globalMoment_two hsol hG hIC1 hA1 hA2 hSize ht

/-- Derivative of the reciprocal second moment: $\frac{d}{dt}(M_2(t)^{-1}) = -\alpha(t)$. -/
theorem hasDerivWithinAt_inv_globalMoment_two {G : S → S → ℝ} {B : ℝ}
    {lam : ℝ → ℕ+ → S → ℝ} {T₁ : ℝ}
    (hsol : IsSpatialCoagSol G lam T₁) (hG : IsBoundedNonnegKernel G B)
    (hIC1 : globalMomentENN lam 1 0 < ⊤)
    (hA1 : HasUniformFirstMomentControl G lam T₁)
    (hA2 : HasUniformSecondMomentControl G lam T₁)
    (hSize : HasSizeSeriesUniformControl G lam T₁)
    (hM2_pos : 0 < globalMoment lam 2 0) {t : ℝ} (ht : t ∈ Ico 0 T₁) :
    HasDerivWithinAt (fun s ↦ (globalMoment lam 2 s)⁻¹) (-effectiveRate G lam t) (Ico 0 T₁) t := by
  have hmono := monotoneOn_globalMoment_two hsol hG hIC1 hA1 hA2 hSize
  have ht_pos : 0 < globalMoment lam 2 t :=
    hM2_pos.trans_le (hmono ⟨le_rfl, ht.1.trans_lt ht.2⟩ ht ht.1)
  refine (HasDerivWithinAt.inv
    (hasDerivWithinAt_globalMoment_two_eq_effectiveRate hsol hG hIC1 hA1 hA2 hSize hM2_pos ht)
    ht_pos.ne').congr_deriv ?_
  have ht_ne : globalMoment lam 2 t ≠ 0 := ht_pos.ne'
  field_simp

/-- Integral identity for the reciprocal second moment:
$M_2(t)^{-1} = M_2(0)^{-1} - \int_0^t \alpha(s)\,ds$. -/
theorem inv_globalMoment_two_eq {G : S → S → ℝ} {B : ℝ}
    {lam : ℝ → ℕ+ → S → ℝ} {T₁ : ℝ}
    (hsol : IsSpatialCoagSol G lam T₁) (hG : IsBoundedNonnegKernel G B)
    (hIC1 : globalMomentENN lam 1 0 < ⊤)
    (hA1 : HasUniformFirstMomentControl G lam T₁)
    (hA2 : HasUniformSecondMomentControl G lam T₁)
    (hSize : HasSizeSeriesUniformControl G lam T₁)
    (hM2_pos : 0 < globalMoment lam 2 0) {t : ℝ} (ht : t ∈ Ico 0 T₁) :
    (globalMoment lam 2 t)⁻¹ =
      (globalMoment lam 2 0)⁻¹ - ∫ s in 0..t, effectiveRate G lam s := by
  have hsub : Icc 0 t ⊆ Ico 0 T₁ := Icc_subset_Ico_right ht.2
  have hcont : ContinuousOn (fun s ↦ (globalMoment lam 2 s)⁻¹) (Icc 0 t) :=
    ((continuousOn_globalMoment_two hsol hG hIC1 hA1 hA2 hSize).mono hsub).inv₀ fun s hs ↦
      (hM2_pos.trans_le ((monotoneOn_globalMoment_two hsol hG hIC1 hA1 hA2 hSize)
        ⟨le_rfl, ht.1.trans_lt ht.2⟩ (hsub hs) hs.1)).ne'
  have hderiv : ∀ s ∈ Ioo 0 t,
      HasDerivWithinAt (fun u ↦ (globalMoment lam 2 u)⁻¹) (-effectiveRate G lam s) (Ioi s) s := by
    intro s hs
    have hd := (hasDerivWithinAt_inv_globalMoment_two hsol hG hIC1 hA1 hA2 hSize hM2_pos
      (hsub ⟨hs.1.le, hs.2.le⟩)).mono hsub
    exact (hd.hasDerivAt (Icc_mem_nhds hs.1 hs.2)).hasDerivWithinAt
  have hint : IntervalIntegrable (fun s ↦ -effectiveRate G lam s) volume 0 t :=
    ((continuousOn_effectiveRate hsol hG hIC1 hA1 hA2 hSize hM2_pos).mono
      hsub).neg.intervalIntegrable_of_Icc ht.1
  have heq := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1 hcont hderiv hint
  rw [intervalIntegral.integral_neg] at heq
  linarith

/-- Explicit Riccati solution formula:
$M_2(t) = \bigl(M_2(0)^{-1} - \int_0^t \alpha(s)\,ds\bigr)^{-1}$. -/
theorem globalMoment_two_eq_inv_sub {G : S → S → ℝ} {B : ℝ}
    {lam : ℝ → ℕ+ → S → ℝ} {T₁ : ℝ}
    (hsol : IsSpatialCoagSol G lam T₁) (hG : IsBoundedNonnegKernel G B)
    (hIC1 : globalMomentENN lam 1 0 < ⊤)
    (hA1 : HasUniformFirstMomentControl G lam T₁)
    (hA2 : HasUniformSecondMomentControl G lam T₁)
    (hSize : HasSizeSeriesUniformControl G lam T₁)
    (hM2_pos : 0 < globalMoment lam 2 0) {t : ℝ} (ht : t ∈ Ico 0 T₁) :
    globalMoment lam 2 t =
      ((globalMoment lam 2 0)⁻¹ - ∫ s in 0..t, effectiveRate G lam s)⁻¹ := by
  rw [← inv_globalMoment_two_eq hsol hG hIC1 hA1 hA2 hSize hM2_pos ht, inv_inv]

/-- If $M_2(t) < \infty$ at some positive time $t > 0$, then $t_{\mathrm{gel}} > 0$. -/
lemma gelationTime_pos_of_fin {lam : ℝ → ℕ+ → S → ℝ} {t : ℝ} (ht : 0 < t)
    (hfin : globalMomentENN lam 2 t < ⊤) : 0 < gelationTime lam :=
  lt_of_lt_of_le (ENNReal.ofReal_pos.2 ht) (ofReal_le_gelationTime ht hfin)

/-- **Exact gelation-time characterization** (`thm:coag-riccati-gelation` (ii)):
$t_{\mathrm{gel}} = \inf \{ t > 0 : \int_0^t \alpha(s)\,ds = M_2(0)^{-1} \}$ in $(0, \infty]$. -/
theorem gelationTime_eq_sInf_integral_effectiveRate {G : S → S → ℝ} {B : ℝ}
    {lam : ℝ → ℕ+ → S → ℝ}
    (hgel_pos : 0 < gelationTime lam)
    (hsol : ∀ T₁ : ℝ, 0 < T₁ → ENNReal.ofReal T₁ < gelationTime lam →
      IsSpatialCoagSol G lam T₁)
    (hG : IsBoundedNonnegKernel G B)
    (hIC1 : globalMomentENN lam 1 0 < ⊤)
    (hA1 : ∀ T₁ : ℝ, 0 < T₁ → ENNReal.ofReal T₁ < gelationTime lam →
      HasUniformFirstMomentControl G lam T₁)
    (hA2 : ∀ T₁ : ℝ, 0 < T₁ → ENNReal.ofReal T₁ < gelationTime lam →
      HasUniformSecondMomentControl G lam T₁)
    (hSize : ∀ T₁ : ℝ, 0 < T₁ → ENNReal.ofReal T₁ < gelationTime lam →
      HasSizeSeriesUniformControl G lam T₁)
    (hblowup : ∀ T : ℝ, 0 < T → gelationTime lam = ENNReal.ofReal T →
      Tendsto (globalMoment lam 2) (𝓝[<] T) atTop)
    (hM2_pos : 0 < globalMoment lam 2 0) :
    gelationTime lam =
      sInf {τ : ℝ≥0∞ | ∃ t : ℝ, 0 < t ∧ ENNReal.ofReal t ≤ gelationTime lam ∧
        IntervalIntegrable (effectiveRate G lam) volume 0 t ∧
        (∫ s in 0..t, effectiveRate G lam s) = (globalMoment lam 2 0)⁻¹ ∧
        τ = ENNReal.ofReal t} := by
  let Sset : Set ℝ≥0∞ :=
    {τ : ℝ≥0∞ | ∃ t : ℝ, 0 < t ∧ ENNReal.ofReal t ≤ gelationTime lam ∧
      IntervalIntegrable (effectiveRate G lam) volume 0 t ∧
      (∫ s in 0..t, effectiveRate G lam s) = (globalMoment lam 2 0)⁻¹ ∧
      τ = ENNReal.ofReal t}
  have hlt_inv (t : ℝ) (ht0 : 0 ≤ t) (ht_gel : ENNReal.ofReal t < gelationTime lam) :
      ∫ s in 0..t, effectiveRate G lam s < (globalMoment lam 2 0)⁻¹ := by
    obtain ⟨T₀, hT₀_lt, hT₀_fin⟩ := (lt_gelationTime_iff ht0).1 ht_gel
    have hT₁_pos : 0 < (t + T₀) / 2 := by linarith
    have hT₁_lt : (t + T₀) / 2 < T₀ := by linarith
    have hT₁_gel : ENNReal.ofReal ((t + T₀) / 2) < gelationTime lam :=
      lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (ht0.trans_lt hT₀_lt)).2 hT₁_lt)
        (ofReal_le_gelationTime (ht0.trans_lt hT₀_lt) hT₀_fin)
    have hs := hsol _ hT₁_pos hT₁_gel
    have ha1 := hA1 _ hT₁_pos hT₁_gel
    have ha2 := hA2 _ hT₁_pos hT₁_gel
    have hsz := hSize _ hT₁_pos hT₁_gel
    have htm : t ∈ Ico 0 ((t + T₀) / 2) := ⟨ht0, by linarith⟩
    have hinv := inv_globalMoment_two_eq hs hG hIC1 ha1 ha2 hsz hM2_pos htm
    have hm2_pos : 0 < globalMoment lam 2 t :=
      hM2_pos.trans_le ((monotoneOn_globalMoment_two hs hG hIC1 ha1 ha2 hsz)
        ⟨le_rfl, hT₁_pos⟩ htm ht0)
    have hinv_pos : 0 < (globalMoment lam 2 t)⁻¹ := inv_pos.2 hm2_pos
    linarith
  change gelationTime lam = sInf Sset
  by_cases htop : gelationTime lam = ⊤
  · have hemp : Sset = ∅ := by
      ext τ
      simp only [Sset, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨t, ht, -, -, hint_eq, rfl⟩
      have hlt := hlt_inv t ht.le (by simp [htop])
      linarith
    rw [hemp, sInf_empty, htop]
  · have hT_pos : 0 < (gelationTime lam).toReal := ENNReal.toReal_pos hgel_pos.ne' htop
    let T : ℝ := (gelationTime lam).toReal
    have hgel_eq : gelationTime lam = ENNReal.ofReal T := (ENNReal.ofReal_toReal htop).symm
    have hT_gt (t : ℝ) (ht : t ∈ Ico 0 T) : ENNReal.ofReal ((t + T) / 2) < gelationTime lam := by
      have h1 : (t + T) / 2 < T := by linarith [ht.2]
      exact hgel_eq ▸ (ENNReal.ofReal_lt_ofReal_iff hT_pos).2 h1
    have hT_mid_pos (t : ℝ) (ht : t ∈ Ico 0 T) : 0 < (t + T) / 2 := by
      linarith [ht.1, hT_pos]
    have hcont_alpha : ContinuousOn (effectiveRate G lam) (Ico 0 T) := by
      intro t ht
      let T₁ := (t + T) / 2
      have hT₁0 := hT_mid_pos t ht
      have hT₁g := hT_gt t ht
      have hsub : Ico 0 T₁ ⊆ Ico 0 T :=
        fun u hu ↦ ⟨hu.1, hu.2.trans (by dsimp [T₁]; linarith [ht.2])⟩
      have hmem : t ∈ Ico 0 T₁ := ⟨ht.1, by dsimp [T₁]; linarith [ht.2]⟩
      have hct := continuousOn_effectiveRate (hsol T₁ hT₁0 hT₁g) hG hIC1
        (hA1 T₁ hT₁0 hT₁g) (hA2 T₁ hT₁0 hT₁g) (hSize T₁ hT₁0 hT₁g) hM2_pos t hmem
      exact hct.mono_of_mem_nhdsWithin (Filter.mem_of_superset
        (inter_mem_nhdsWithin (Ico 0 T) (Iio_mem_nhds (by dsimp [T₁]; linarith [ht.2])))
        fun u hu ↦ ⟨hu.1.1, hu.2⟩)
    have hbdd_alpha : ∀ t ∈ Ico 0 T, ‖effectiveRate G lam t‖ ≤ B := by
      intro t ht
      let T₁ := (t + T) / 2
      have hT₁0 := hT_mid_pos t ht
      have hT₁g := hT_gt t ht
      have ht' : t ∈ Ico 0 T₁ := ⟨ht.1, by dsimp [T₁]; linarith [ht.2]⟩
      have hnn : ∀ i x, 0 ≤ lam t i x := fun i x ↦ (hsol T₁ hT₁0 hT₁g).1 t ht' i x
      have hM2_pos_t : 0 < globalMoment lam 2 t :=
        hM2_pos.trans_le ((monotoneOn_globalMoment_two (hsol T₁ hT₁0 hT₁g) hG hIC1
          (hA1 T₁ hT₁0 hT₁g) (hA2 T₁ hT₁0 hT₁g) (hSize T₁ hT₁0 hT₁g))
          ⟨le_rfl, hT₁0⟩ ht' ht.1)
      rw [Real.norm_of_nonneg (effectiveRate_nonneg hG.nonneg hnn)]
      exact effectiveRate_le_bound hG hnn ((hA2 T₁ hT₁0 hT₁g).1 t ht') hM2_pos_t
    have hint_T : IntervalIntegrable (effectiveRate G lam) volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT_pos.le]
      have hIoo : IntegrableOn (effectiveRate G lam) (Ioo 0 T) volume := by
        refine ⟨(hcont_alpha.mono Ioo_subset_Ico_self).aestronglyMeasurable measurableSet_Ioo,
          HasFiniteIntegral.restrict_of_bounded B measure_Ioo_lt_top ?_⟩
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact hbdd_alpha t (Ioo_subset_Ico_self ht)
      exact hIoo.congr_set_ae Ioo_ae_eq_Ioc.symm
    have hT_eq : ∫ s in 0..T, effectiveRate G lam s = (globalMoment lam 2 0)⁻¹ := by
      have hprim : ContinuousOn (fun t ↦ ∫ s in 0..t, effectiveRate G lam s) (Icc 0 T) :=
        uIcc_of_le hT_pos.le ▸
          intervalIntegral.continuousOn_primitive_interval' hint_T left_mem_uIcc
      have hsub_nhds : 𝓝[<] T ≤ 𝓝[Icc 0 T] T :=
        le_inf nhdsWithin_le_nhds
          (le_principal_iff.2 (mem_of_superset (Ioo_mem_nhdsLT hT_pos) Ioo_subset_Icc_self))
      have hlim_int : Tendsto (fun t ↦ ∫ s in 0..t, effectiveRate G lam s) (𝓝[<] T)
          (𝓝 (∫ s in 0..T, effectiveRate G lam s)) :=
        (hprim T ⟨hT_pos.le, le_rfl⟩).tendsto.mono_left hsub_nhds
      have hlim_rhs : Tendsto (fun t ↦ (globalMoment lam 2 0)⁻¹ - (globalMoment lam 2 t)⁻¹)
          (𝓝[<] T) (𝓝 ((globalMoment lam 2 0)⁻¹ - 0)) :=
        tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp (hblowup T hT_pos hgel_eq))
      have heq_ev : (fun t ↦ ∫ s in 0..t, effectiveRate G lam s) =ᶠ[𝓝[<] T]
          (fun t ↦ (globalMoment lam 2 0)⁻¹ - (globalMoment lam 2 t)⁻¹) := by
        filter_upwards [Ioo_mem_nhdsLT hT_pos] with t ht
        have hT₁0 : 0 < (t + T) / 2 := by linarith [ht.1]
        have hT₁g := hT_gt t (Ioo_subset_Ico_self ht)
        have hinv := inv_globalMoment_two_eq (hsol _ hT₁0 hT₁g) hG hIC1
          (hA1 _ hT₁0 hT₁g) (hA2 _ hT₁0 hT₁g) (hSize _ hT₁0 hT₁g) hM2_pos
          ⟨ht.1.le, by linarith [ht.2]⟩
        linarith
      have hlim_rhs' := hlim_rhs.congr' heq_ev.symm
      simpa using tendsto_nhds_unique hlim_int hlim_rhs'
    have hmem : ENNReal.ofReal T ∈ Sset := ⟨T, hT_pos, le_of_eq hgel_eq.symm, hint_T, hT_eq, rfl⟩
    have hle_all : ∀ τ ∈ Sset, ENNReal.ofReal T ≤ τ := by
      rintro τ ⟨t, ht0, ht_le, -, hint_eq, rfl⟩
      by_contra hlt
      rw [not_le] at hlt
      have hbad := hlt_inv t ht0.le (hgel_eq ▸ hlt)
      linarith
    rw [hgel_eq]
    exact le_antisymm (le_csInf ⟨_, hmem⟩ hle_all) (csInf_le (OrderBot.bddBelow Sset) hmem)

end RiccatiGelation

/-! ### Section 5: General Gelation-Time Bounds and Constant-Kernel Equality -/

section GeneralBounds

variable {S : Type*} [Nonempty S]

omit [Nonempty S] in
/-- Lower bound on the effective rate (`cor:coag-general-bounds` (i)):
$\inf G \le \alpha(t)$. -/
theorem kernelInf_le_effectiveRate {G : S → S → ℝ} {B : ℝ} (hG : IsBoundedNonnegKernel G B)
    {lam : ℝ → ℕ+ → S → ℝ} {t : ℝ} (hnn : ∀ i x, 0 ≤ lam t i x)
    (hM2 : globalMomentENN lam 2 t < ⊤) (hpos : 0 < globalMoment lam 2 t) :
    kernelInf G ≤ effectiveRate G lam t := by
  have h_le : ∀ x y, kernelInf G * normSecondMoment lam t x * normSecondMoment lam t y ≤
      G x y * normSecondMoment lam t x * normSecondMoment lam t y := fun x y ↦
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (kernelInf_le hG x y)
      (normSecondMoment_nonneg hnn x)) (normSecondMoment_nonneg hnn y)
  have hp_sum := summable_normSecondMoment hnn hM2
  have hp_one := tsum_normSecondMoment_eq_one hpos
  have hy_lhs (x : S) :
      Summable fun y : S ↦ kernelInf G * normSecondMoment lam t x * normSecondMoment lam t y :=
    hp_sum.mul_left _
  have hy_rhs (x : S) :
      Summable fun y : S ↦ G x y * normSecondMoment lam t x * normSecondMoment lam t y :=
    Summable.of_nonneg_of_le (fun y ↦ mul_nonneg (mul_nonneg (hG.nonneg x y)
      (normSecondMoment_nonneg hnn x)) (normSecondMoment_nonneg hnn y))
      (fun y ↦ mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hG.le x y)
        (normSecondMoment_nonneg hnn x)) (normSecondMoment_nonneg hnn y))
      (hp_sum.mul_left (B * normSecondMoment lam t x))
  have hx_le (x : S) :
      kernelInf G * normSecondMoment lam t x ≤
        ∑' y : S, G x y * normSecondMoment lam t x * normSecondMoment lam t y := by
    have h := (hy_lhs x).tsum_le_tsum (h_le x) (hy_rhs x)
    rwa [hp_sum.tsum_mul_left (kernelInf G * normSecondMoment lam t x), hp_one, mul_one] at h
  have hx_rhs : Summable fun x : S ↦
      ∑' y : S, G x y * normSecondMoment lam t x * normSecondMoment lam t y :=
    Summable.of_nonneg_of_le (fun x ↦ tsum_nonneg fun y ↦ mul_nonneg (mul_nonneg (hG.nonneg x y)
      (normSecondMoment_nonneg hnn x)) (normSecondMoment_nonneg hnn y))
      (fun x ↦ by
        have h := (hy_rhs x).tsum_le_tsum (fun y ↦ mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hG.le x y) (normSecondMoment_nonneg hnn x))
          (normSecondMoment_nonneg hnn y)) (hp_sum.mul_left (B * normSecondMoment lam t x))
        rwa [hp_sum.tsum_mul_left, hp_one, mul_one] at h)
      (hp_sum.mul_left B)
  have h := (hp_sum.mul_left (kernelInf G)).tsum_le_tsum hx_le hx_rhs
  rwa [hp_sum.tsum_mul_left, hp_one, mul_one] at h

omit [Nonempty S] in
/-- Upper bound on the effective rate (`cor:coag-general-bounds` (i)):
$\alpha(t) \le \sup G$. -/
theorem effectiveRate_le_kernelSup {G : S → S → ℝ} {B : ℝ} (hG : IsBoundedNonnegKernel G B)
    {lam : ℝ → ℕ+ → S → ℝ} {t : ℝ} (hnn : ∀ i x, 0 ≤ lam t i x)
    (hM2 : globalMomentENN lam 2 t < ⊤) (hpos : 0 < globalMoment lam 2 t) :
    effectiveRate G lam t ≤ kernelSup G :=
  effectiveRate_le_bound ⟨hG.nonneg, fun x y ↦ le_kernelSup hG x y⟩ hnn hM2 hpos

/-- Lower bound on the gelation time (`cor:coag-general-bounds` (i)):
$(\sup G \cdot M_2(0))^{-1} \le t_{\mathrm{gel}}$. -/
theorem inv_kernelSup_le_gelationTime {G : S → S → ℝ} {B : ℝ}
    {lam : ℝ → ℕ+ → S → ℝ}
    (hgel_pos : 0 < gelationTime lam)
    (hsol : ∀ T₁ : ℝ, 0 < T₁ → ENNReal.ofReal T₁ < gelationTime lam →
      IsSpatialCoagSol G lam T₁)
    (hG : IsBoundedNonnegKernel G B)
    (hIC1 : globalMomentENN lam 1 0 < ⊤)
    (hA1 : ∀ T₁ : ℝ, 0 < T₁ → ENNReal.ofReal T₁ < gelationTime lam →
      HasUniformFirstMomentControl G lam T₁)
    (hA2 : ∀ T₁ : ℝ, 0 < T₁ → ENNReal.ofReal T₁ < gelationTime lam →
      HasUniformSecondMomentControl G lam T₁)
    (hSize : ∀ T₁ : ℝ, 0 < T₁ → ENNReal.ofReal T₁ < gelationTime lam →
      HasSizeSeriesUniformControl G lam T₁)
    (hblowup : ∀ T : ℝ, 0 < T → gelationTime lam = ENNReal.ofReal T →
      Tendsto (globalMoment lam 2) (𝓝[<] T) atTop)
    (hM2_pos : 0 < globalMoment lam 2 0) :
    (ENNReal.ofReal (kernelSup G * globalMoment lam 2 0))⁻¹ ≤ gelationTime lam := by
  have hchar := gelationTime_eq_sInf_integral_effectiveRate hgel_pos hsol hG hIC1 hA1 hA2 hSize
    hblowup hM2_pos
  rw [hchar]
  refine le_sInf ?_
  rintro τ ⟨t, ht0, ht_le, hint, hint_eq, rfl⟩
  have hb0 : 0 ≤ kernelSup G := (kernelInf_nonneg hG).trans (kernelInf_le_kernelSup hG)
  have hle_bt : ∫ s in 0..t, effectiveRate G lam s ≤ kernelSup G * t := by
    have hconst : kernelSup G * t = ∫ _s in 0..t, kernelSup G := by
      simp [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    rw [hconst, intervalIntegral.integral_of_le ht0.le, intervalIntegral.integral_of_le ht0.le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hInt_Ioo : IntegrableOn (effectiveRate G lam) (Ioo 0 t) volume :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht0.le).1 hint).congr_set_ae
        MeasureTheory.Ioo_ae_eq_Ioc
    have hConst_Ioo : IntegrableOn (fun _ : ℝ ↦ kernelSup G) (Ioo 0 t) volume :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    refine setIntegral_mono_on hInt_Ioo hConst_Ioo measurableSet_Ioo fun s hs ↦ ?_
    have hs_gel : ENNReal.ofReal s < gelationTime lam :=
      lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff ht0).2 hs.2) ht_le
    obtain ⟨T₀, hT₀_lt, hT₀_fin⟩ := (lt_gelationTime_iff hs.1.le).1 hs_gel
    have hT₁0 : 0 < (s + T₀) / 2 := by linarith [hs.1, hT₀_lt]
    have hT₁g : ENNReal.ofReal ((s + T₀) / 2) < gelationTime lam :=
      lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (hs.1.le.trans_lt hT₀_lt)).2
        (by linarith)) (ofReal_le_gelationTime (hs.1.le.trans_lt hT₀_lt) hT₀_fin)
    have hs' : s ∈ Ico 0 ((s + T₀) / 2) := ⟨hs.1.le, by linarith⟩
    have hm2_pos : 0 < globalMoment lam 2 s :=
      hM2_pos.trans_le ((monotoneOn_globalMoment_two (hsol _ hT₁0 hT₁g) hG hIC1
        (hA1 _ hT₁0 hT₁g) (hA2 _ hT₁0 hT₁g) (hSize _ hT₁0 hT₁g))
        ⟨le_rfl, hT₁0⟩ hs' hs.1.le)
    exact effectiveRate_le_kernelSup hG (fun i x ↦ (hsol _ hT₁0 hT₁g).1 s hs' i x)
      ((hA2 _ hT₁0 hT₁g).1 s hs') hm2_pos
  have hb_pos : 0 < kernelSup G := by
    by_contra hnot
    have hb_eq : kernelSup G = 0 := le_antisymm (le_of_not_gt hnot) hb0
    rw [hb_eq, zero_mul, hint_eq] at hle_bt
    linarith [inv_pos.2 hM2_pos]
  have hbm_pos : 0 < kernelSup G * globalMoment lam 2 0 := mul_pos hb_pos hM2_pos
  have hle_t : (kernelSup G * globalMoment lam 2 0)⁻¹ ≤ t := by
    rw [inv_le_iff_one_le_mul₀ hbm_pos]
    have h2 : (globalMoment lam 2 0)⁻¹ ≤ kernelSup G * t := hint_eq ▸ hle_bt
    calc 1 = globalMoment lam 2 0 * (globalMoment lam 2 0)⁻¹ :=
          (mul_inv_cancel₀ hM2_pos.ne').symm
      _ ≤ globalMoment lam 2 0 * (kernelSup G * t) :=
          mul_le_mul_of_nonneg_left h2 hM2_pos.le
      _ = t * (kernelSup G * globalMoment lam 2 0) := by ring
  rw [← ENNReal.ofReal_inv_of_pos hbm_pos]
  exact ENNReal.ofReal_le_ofReal hle_t

/-- Upper bound on the gelation time (`cor:coag-general-bounds` (i)):
$t_{\mathrm{gel}} \le (\inf G \cdot M_2(0))^{-1}$. -/
theorem gelationTime_le_inv_kernelInf {G : S → S → ℝ} {B : ℝ}
    {lam : ℝ → ℕ+ → S → ℝ}
    (hsol : ∀ T₁ : ℝ, 0 < T₁ → ENNReal.ofReal T₁ < gelationTime lam →
      IsSpatialCoagSol G lam T₁)
    (hG : IsBoundedNonnegKernel G B)
    (hIC1 : globalMomentENN lam 1 0 < ⊤)
    (hA1 : ∀ T₁ : ℝ, 0 < T₁ → ENNReal.ofReal T₁ < gelationTime lam →
      HasUniformFirstMomentControl G lam T₁)
    (hA2 : ∀ T₁ : ℝ, 0 < T₁ → ENNReal.ofReal T₁ < gelationTime lam →
      HasUniformSecondMomentControl G lam T₁)
    (hSize : ∀ T₁ : ℝ, 0 < T₁ → ENNReal.ofReal T₁ < gelationTime lam →
      HasSizeSeriesUniformControl G lam T₁)
    (hM2_pos : 0 < globalMoment lam 2 0) :
    gelationTime lam ≤ (ENNReal.ofReal (kernelInf G * globalMoment lam 2 0))⁻¹ := by
  by_cases ha0 : kernelInf G = 0
  · simp [ha0]
  · have ha_pos : 0 < kernelInf G := lt_of_le_of_ne (kernelInf_nonneg hG) (Ne.symm ha0)
    have ham_pos : 0 < kernelInf G * globalMoment lam 2 0 := mul_pos ha_pos hM2_pos
    rw [gelationTime_def]
    refine sSup_le ?_
    rintro τ ⟨t, ht0, ht_fin, rfl⟩
    have ht_le_gel : ENNReal.ofReal t ≤ gelationTime lam := ofReal_le_gelationTime ht0 ht_fin
    have hle_t : t ≤ (kernelInf G * globalMoment lam 2 0)⁻¹ := by
      by_contra hgt
      rw [not_le] at hgt
      let u := ((kernelInf G * globalMoment lam 2 0)⁻¹ + t) / 2
      have hu0 : 0 < u := by dsimp [u]; linarith [inv_pos.2 ham_pos, ht0]
      have hut : u < t := by dsimp [u]; linarith
      have hu_lt_gel : ENNReal.ofReal u < gelationTime lam :=
        lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff ht0).2 hut) ht_le_gel
      obtain ⟨T₀, hT₀_lt, hT₀_fin⟩ := (lt_gelationTime_iff hu0.le).1 hu_lt_gel
      have hT₁0 : 0 < (u + T₀) / 2 := by linarith
      have hT₁g : ENNReal.ofReal ((u + T₀) / 2) < gelationTime lam :=
        lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (hu0.le.trans_lt hT₀_lt)).2
          (by linarith)) (ofReal_le_gelationTime (hu0.le.trans_lt hT₀_lt) hT₀_fin)
      have hs := hsol _ hT₁0 hT₁g
      have ha1 := hA1 _ hT₁0 hT₁g
      have ha2 := hA2 _ hT₁0 hT₁g
      have hsz := hSize _ hT₁0 hT₁g
      have hum : u ∈ Ico 0 ((u + T₀) / 2) := ⟨hu0.le, by linarith⟩
      have hinv := inv_globalMoment_two_eq hs hG hIC1 ha1 ha2 hsz hM2_pos hum
      have hm2_u_pos : 0 < globalMoment lam 2 u :=
        hM2_pos.trans_le ((monotoneOn_globalMoment_two hs hG hIC1 ha1 ha2 hsz)
          ⟨le_rfl, hT₁0⟩ hum hu0.le)
      have hint_u : IntervalIntegrable (effectiveRate G lam) volume 0 u :=
        ((continuousOn_effectiveRate hs hG hIC1 ha1 ha2 hsz hM2_pos).mono
          (Icc_subset_Ico_right hum.2)).intervalIntegrable_of_Icc hu0.le
      have hle_int : kernelInf G * u ≤ ∫ s in 0..u, effectiveRate G lam s := by
        have hconst : kernelInf G * u = ∫ _s in 0..u, kernelInf G := by
          simp [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
        rw [hconst]
        refine intervalIntegral.integral_mono_on hu0.le intervalIntegrable_const hint_u
          fun s hs_mem ↦ ?_
        have hs' : s ∈ Ico 0 ((u + T₀) / 2) := ⟨hs_mem.1, hs_mem.2.trans_lt hum.2⟩
        have hm2_s_pos : 0 < globalMoment lam 2 s :=
          hM2_pos.trans_le ((monotoneOn_globalMoment_two hs hG hIC1 ha1 ha2 hsz)
            ⟨le_rfl, hT₁0⟩ hs' hs_mem.1)
        exact kernelInf_le_effectiveRate hG (fun i x ↦ hs.1 s hs' i x) (ha2.1 s hs') hm2_s_pos
      have hlt_inv : ∫ s in 0..u, effectiveRate G lam s < (globalMoment lam 2 0)⁻¹ := by
        linarith [inv_pos.2 hm2_u_pos]
      have hu_lt_inv : (kernelInf G * globalMoment lam 2 0)⁻¹ < u := by
        dsimp [u]; linarith
      have h1 : (globalMoment lam 2 0)⁻¹ < kernelInf G * u :=
        calc (globalMoment lam 2 0)⁻¹
            = kernelInf G * (kernelInf G * globalMoment lam 2 0)⁻¹ := by
                field_simp [ha_pos.ne', hM2_pos.ne']
          _ < kernelInf G * u := mul_lt_mul_of_pos_left hu_lt_inv ha_pos
      linarith
    rw [← ENNReal.ofReal_inv_of_pos ham_pos]
    exact ENNReal.ofReal_le_ofReal hle_t

/-- Unit-bounded kernel corollary (`cor:coag-general-bounds` (i)): if $\sup G \le 1$, then
$M_2(0)^{-1} \le t_{\mathrm{gel}}$. -/
theorem inv_globalMoment_two_zero_le_gelationTime_of_kernelSup_le_one
    {G : S → S → ℝ} {B : ℝ} {lam : ℝ → ℕ+ → S → ℝ}
    (hgel_pos : 0 < gelationTime lam)
    (hsol : ∀ T₁ : ℝ, 0 < T₁ → ENNReal.ofReal T₁ < gelationTime lam →
      IsSpatialCoagSol G lam T₁)
    (hG : IsBoundedNonnegKernel G B)
    (hIC1 : globalMomentENN lam 1 0 < ⊤)
    (hA1 : ∀ T₁ : ℝ, 0 < T₁ → ENNReal.ofReal T₁ < gelationTime lam →
      HasUniformFirstMomentControl G lam T₁)
    (hA2 : ∀ T₁ : ℝ, 0 < T₁ → ENNReal.ofReal T₁ < gelationTime lam →
      HasUniformSecondMomentControl G lam T₁)
    (hSize : ∀ T₁ : ℝ, 0 < T₁ → ENNReal.ofReal T₁ < gelationTime lam →
      HasSizeSeriesUniformControl G lam T₁)
    (hblowup : ∀ T : ℝ, 0 < T → gelationTime lam = ENNReal.ofReal T →
      Tendsto (globalMoment lam 2) (𝓝[<] T) atTop)
    (hM2_pos : 0 < globalMoment lam 2 0) (hb1 : kernelSup G ≤ 1) :
    (ENNReal.ofReal (globalMoment lam 2 0))⁻¹ ≤ gelationTime lam := by
  have hle : ENNReal.ofReal (kernelSup G * globalMoment lam 2 0) ≤
      ENNReal.ofReal (globalMoment lam 2 0) :=
    ENNReal.ofReal_le_ofReal (by nlinarith)
  exact (ENNReal.inv_le_inv.2 hle).trans (inv_kernelSup_le_gelationTime hgel_pos hsol hG hIC1 hA1
    hA2 hSize hblowup hM2_pos)

/-- Explicit upper-bound kernel form of the lower gelation-time bound (`thm:coag-riccati-gelation`):
$(B \cdot M_2(0))^{-1} \le t_{\mathrm{gel}}$. -/
theorem inv_bound_mul_le_gelationTime {G : S → S → ℝ} {B : ℝ} {lam : ℝ → ℕ+ → S → ℝ}
    (hgel_pos : 0 < gelationTime lam)
    (hsol : ∀ T₁ : ℝ, 0 < T₁ → ENNReal.ofReal T₁ < gelationTime lam →
      IsSpatialCoagSol G lam T₁)
    (hG : IsBoundedNonnegKernel G B)
    (hIC1 : globalMomentENN lam 1 0 < ⊤)
    (hA1 : ∀ T₁ : ℝ, 0 < T₁ → ENNReal.ofReal T₁ < gelationTime lam →
      HasUniformFirstMomentControl G lam T₁)
    (hA2 : ∀ T₁ : ℝ, 0 < T₁ → ENNReal.ofReal T₁ < gelationTime lam →
      HasUniformSecondMomentControl G lam T₁)
    (hSize : ∀ T₁ : ℝ, 0 < T₁ → ENNReal.ofReal T₁ < gelationTime lam →
      HasSizeSeriesUniformControl G lam T₁)
    (hblowup : ∀ T : ℝ, 0 < T → gelationTime lam = ENNReal.ofReal T →
      Tendsto (globalMoment lam 2) (𝓝[<] T) atTop)
    (hM2_pos : 0 < globalMoment lam 2 0) :
    (ENNReal.ofReal (B * globalMoment lam 2 0))⁻¹ ≤ gelationTime lam := by
  have hle : ENNReal.ofReal (kernelSup G * globalMoment lam 2 0) ≤
      ENNReal.ofReal (B * globalMoment lam 2 0) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (kernelSup_le_bound hG) hM2_pos.le)
  exact (ENNReal.inv_le_inv.2 hle).trans (inv_kernelSup_le_gelationTime hgel_pos hsol hG hIC1 hA1
    hA2 hSize hblowup hM2_pos)

omit [Nonempty S] in
/-- Effective rate for a spatially constant kernel $G \equiv C$: $\alpha(t) = C$. -/
theorem effectiveRate_eq_of_const_kernel {G : S → S → ℝ} {C : ℝ}
    (hC : ∀ x y, G x y = C) {lam : ℝ → ℕ+ → S → ℝ} {t : ℝ}
    (hnn : ∀ i x, 0 ≤ lam t i x) (hM2 : globalMomentENN lam 2 t < ⊤)
    (hpos : 0 < globalMoment lam 2 t) :
    effectiveRate G lam t = C := by
  have hp_sum := summable_normSecondMoment hnn hM2
  have hp_one := tsum_normSecondMoment_eq_one hpos
  simp only [effectiveRate_def, hC]
  have heq (x : S) : (∑' y : S, C * normSecondMoment lam t x * normSecondMoment lam t y) =
      C * normSecondMoment lam t x := by
    rw [hp_sum.tsum_mul_left (C * normSecondMoment lam t x), hp_one, mul_one]
  simp_rw [heq, hp_sum.tsum_mul_left C, hp_one, mul_one]

/-- Exact gelation time for a spatially constant kernel $G \equiv C \ge 0$:
$t_{\mathrm{gel}} = (C \cdot M_2(0))^{-1}$ (with $0^{-1} = \infty$). -/
theorem gelationTime_eq_of_const_kernel {G : S → S → ℝ} {B C : ℝ}
    {lam : ℝ → ℕ+ → S → ℝ}
    (hgel_pos : 0 < gelationTime lam)
    (hsol : ∀ T₁ : ℝ, 0 < T₁ → ENNReal.ofReal T₁ < gelationTime lam →
      IsSpatialCoagSol G lam T₁)
    (hG : IsBoundedNonnegKernel G B) (hC : ∀ x y, G x y = C)
    (hIC1 : globalMomentENN lam 1 0 < ⊤)
    (hA1 : ∀ T₁ : ℝ, 0 < T₁ → ENNReal.ofReal T₁ < gelationTime lam →
      HasUniformFirstMomentControl G lam T₁)
    (hA2 : ∀ T₁ : ℝ, 0 < T₁ → ENNReal.ofReal T₁ < gelationTime lam →
      HasUniformSecondMomentControl G lam T₁)
    (hSize : ∀ T₁ : ℝ, 0 < T₁ → ENNReal.ofReal T₁ < gelationTime lam →
      HasSizeSeriesUniformControl G lam T₁)
    (hblowup : ∀ T : ℝ, 0 < T → gelationTime lam = ENNReal.ofReal T →
      Tendsto (globalMoment lam 2) (𝓝[<] T) atTop)
    (hM2_pos : 0 < globalMoment lam 2 0) :
    gelationTime lam = (ENNReal.ofReal (C * globalMoment lam 2 0))⁻¹ := by
  have ha : kernelInf G = C := by simp [kernelInf_def, hC]
  have hb : kernelSup G = C := by simp [kernelSup_def, hC]
  have h1 := inv_kernelSup_le_gelationTime hgel_pos hsol hG hIC1 hA1 hA2 hSize hblowup hM2_pos
  have h2 := gelationTime_le_inv_kernelInf hsol hG hIC1 hA1 hA2 hSize hM2_pos
  rw [hb] at h1
  rw [ha] at h2
  exact le_antisymm h2 h1

/-- Constant-kernel equality criterion (`cor:coag-general-bounds` (ii)): the general bounds
$(\sup G \cdot M_2(0))^{-1}$ and $(\inf G \cdot M_2(0))^{-1}$ coincide if and only if $G$ is
spatially constant. -/
theorem gelationTime_bounds_eq_iff {G : S → S → ℝ} {B : ℝ} (hG : IsBoundedNonnegKernel G B)
    {M₂₀ : ℝ} (hM₂₀ : 0 < M₂₀) :
    (ENNReal.ofReal (kernelSup G * M₂₀))⁻¹ = (ENNReal.ofReal (kernelInf G * M₂₀))⁻¹ ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, G x y = C := by
  constructor
  · intro h
    have heq : ENNReal.ofReal (kernelSup G * M₂₀) = ENNReal.ofReal (kernelInf G * M₂₀) :=
      inv_injective h
    have hmul : kernelSup G * M₂₀ = kernelInf G * M₂₀ :=
      (ENNReal.ofReal_eq_ofReal_iff
        (mul_nonneg ((kernelInf_nonneg hG).trans (kernelInf_le_kernelSup hG)) hM₂₀.le)
        (mul_nonneg (kernelInf_nonneg hG) hM₂₀.le)).1 heq
    exact (kernelSup_eq_kernelInf_iff hG).1 (mul_right_cancel₀ hM₂₀.ne' hmul)
  · rintro ⟨C, _, hC⟩
    simp [kernelInf_def, kernelSup_def, hC]

end GeneralBounds

end Coagulation
